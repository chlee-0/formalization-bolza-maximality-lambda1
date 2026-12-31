/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutAngularBankPartition
import all Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotReparametrization
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutBankArcTopology

open Set Topology Convexity PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft
open CutMeshCellRealization CutMeshEqualityPantsEdgeInterval
open CutMeshExistSlotReparametrization (edgeInterval_positive)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutSimplexLabels
open TorusTwoHoledCutBankCoordinates TorusTwoHoledCutAngularBankPartition
open TorusTwoHoledCutEdgeParameters (closed_edge_range)

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {D : Core A} {k : Fin D.count} {m : ℕ} {G : Fin m → C(FaceDomain, D.piece k)}

private theorem positive_edge_preconnected : IsPreconnected (positiveWeights : Set EdgeDomain) := by
  let f : EdgeDomain → ℝ := Subtype.val ∘ edgeInterval
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp edgeInterval.isEmbedding
  apply hf.isInducing.isPreconnected_image.mp
  have himage : f '' positiveWeights = Ioo (0 : ℝ) 1 := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (edgeInterval_positive t).mp ht
    · intro hy
      obtain ⟨t, he⟩ := edgeInterval.surjective ⟨y, ⟨hy.1.le, hy.2.le⟩⟩
      have ht : (edgeInterval t).val = y := congrArg (fun z : unitInterval => z.val) he
      refine ⟨t, (edgeInterval_positive t).mpr ?_, ht⟩
      rwa [ht]
  rw [himage]
  exact isPreconnected_Ioo

theorem bankEdge_image (N : Numbering G) (q : Fin n × Bool) (a : Fin N.e)
    (hsat : (Subtype.val : D.piece k → X.carrier) '' (edgeMap N a '' positiveWeights) ⊆ bank A q) :
    bankPoint A q '' bankEdge N q a =
      (Subtype.val : D.piece k → X.carrier) '' (edgeMap N a '' positiveWeights) :=
  image_preimage_eq_of_subset hsat

theorem bankEdge_isPreconnected (N : Numbering G) (q : Fin n × Bool) (a : Fin N.e)
    (hsat : (Subtype.val : D.piece k → X.carrier) '' (edgeMap N a '' positiveWeights) ⊆ bank A q) :
    IsPreconnected (bankEdge N q a) := by
  have hEmb := (bankPoint_continuous A q).isClosedEmbedding (bankPoint_injective A q)
  apply hEmb.isEmbedding.isInducing.isPreconnected_image.mp
  rw [bankEdge_image N q a hsat]
  exact (positive_edge_preconnected.image _ (edgeMap N a).continuous.continuousOn).image _
    continuous_subtype_val.continuousOn

/-- A bank arc is relatively open because the other closed edge
images and the finite marked vertices comprise its complement. -/
theorem bankEdge_isOpen (N : Numbering G) (q : Fin n × Bool) (a : Fin N.e)
    (hcover : (⋃ b, bankEdge N q b) = (bankMarks N q)ᶜ)
    (hdis : Pairwise fun b r => Disjoint (bankEdge N q b) (bankEdge N q r)) :
    IsOpen (bankEdge N q a) := by
  let K (b : Fin N.e) :=
    bankPoint A q ⁻¹' range (fun t : EdgeDomain => (edgeMap N b t).val)
  have hclosed (b : Fin N.e) : IsClosed (K b) :=
    (isCompact_range (continuous_subtype_val.comp (edgeMap N b).continuous)).isClosed.preimage
      (bankPoint_continuous A q)
  have hK (b : Fin N.e) : K b ⊆ bankEdge N q b ∪ bankMarks N q := by
    rintro θ ⟨t, ht⟩
    rcases edge_positive_or_vertex t with hp | ⟨j, rfl⟩
    · exact Or.inl ⟨edgeMap N b t, ⟨t, hp, rfl⟩, ht⟩
    · exact Or.inr ⟨edgeCorner N b j, (congrArg Subtype.val (edgeMap_vertex N b j)).symm.trans ht⟩
  have hsub (b : Fin N.e) : bankEdge N q b ⊆ K b := by
    rintro _ ⟨_, ⟨t, _, rfl⟩, ht⟩
    exact ⟨t, ht⟩
  have he : (bankEdge N q a)ᶜ = bankMarks N q ∪ ⋃ b : {b : Fin N.e // b ≠ a}, K b.val := by
    ext θ
    constructor
    · intro h
      by_cases hm : θ ∈ bankMarks N q
      · exact Or.inl hm
      · obtain ⟨b, hb⟩ := mem_iUnion.mp (hcover.symm.le hm)
        have hn : b ≠ a := by
          intro hba
          apply h
          rwa [← hba]
        exact Or.inr (mem_iUnion.mpr ⟨⟨b, hn⟩, hsub b hb⟩)
    · intro h ha
      have hn : θ ∉ bankMarks N q :=
        hcover.le (mem_iUnion.mpr ⟨a, ha⟩)
      rcases h with hm | hother
      · exact hn hm
      · obtain ⟨b, hb⟩ := mem_iUnion.mp hother
        rcases hK b.val hb with hb' | hm
        · exact disjoint_left.mp (hdis b.property) hb' ha
        · exact hn hm
  apply isClosed_compl_iff.mp
  rw [he]
  exact (bankMarks_finite N q).isClosed.union
    (isClosed_iUnion_of_finite fun b : {b : Fin N.e // b ≠ a} => hclosed b.val)

/-- Containment of an open edge in a signed bank also places its
endpoints on that bank. -/
theorem closed_edge_subset_bank (N : Numbering G) (q : Fin n × Bool) (a : Fin N.e)
    (hsat : (Subtype.val : D.piece k → X.carrier) '' (edgeMap N a '' positiveWeights) ⊆ bank A q)
    (t : EdgeDomain) : (edgeMap N a t).val ∈ bank A q := by
  have hb : IsClosed (bank A q) := (isCompact_range (bankPoint_continuous A q)).isClosed
  have hpre : IsClosed ((Subtype.val : D.piece k → X.carrier) ⁻¹' bank A q) :=
    hb.preimage continuous_subtype_val
  have hsub : edgeMap N a '' positiveWeights ⊆
      (Subtype.val : D.piece k → X.carrier) ⁻¹' bank A q :=
    fun y hy => hsat ⟨y, hy, rfl⟩
  have hcl := closure_minimal hsub hpre
  rw [closed_edge_range (edgeMap N a)] at hcl
  exact hcl (mem_range_self t)

theorem bankMarks_nonempty (N : Numbering G) (q : Fin n × Bool)
    (hcover : (⋃ a, bankEdge N q a) = (bankMarks N q)ᶜ)
    (hsat : ∀ a, (bankEdge N q a).Nonempty →
      (Subtype.val : D.piece k → X.carrier) '' (edgeMap N a '' positiveWeights) ⊆ bank A q) :
    (bankMarks N q).Nonempty := by
  by_cases h0 : (0 : UnitAddCircle) ∈ bankMarks N q
  · exact ⟨0, h0⟩
  · obtain ⟨a, ha⟩ := mem_iUnion.mp (hcover.symm.le h0)
    have hb := closed_edge_subset_bank N q a (hsat a ⟨0, ha⟩) (StdSimplex.single 0)
    obtain ⟨θ, hθ⟩ := hb
    have he : bankPoint A q θ = (edgeMap N a (StdSimplex.single 0)).val := hθ
    exact ⟨θ, edgeCorner N a 0, (congrArg Subtype.val (edgeMap_vertex N a 0)).symm.trans he.symm⟩

end Bolza.TorusTwoHoledCutBankArcTopology
