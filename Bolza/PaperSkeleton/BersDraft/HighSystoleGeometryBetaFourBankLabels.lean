/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutFourBankComparison
import all Bolza.TorusTwoHoledCutFourBankComparison
import all Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankModel
import all Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaWindingDescent
import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaModelBanks
import Mathlib.Tactic.Choose
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankLabels

open Set Function Metric Topology Model Geodesics
open ThinPartFermi (Plane)
open TorusTwoHoledGeomMinimum (fourHoledRegion)
open TorusTwoHoledCutModelBoundary
open TorusTwoHoledCutMeshCore TorusTwoHoledCutPieces
open HighSystoleGeometryBetaModelBanks
open HighSystoleGeometryBetaFourBankModel (radius_pos)
open HighSystoleGeometryBetaWindingDescent (model_compact)

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val}
variable {D : Pieces c₀ α} {k : Fin D.count}

private abbrev cutBank (T : PieceMesh D k) (i : Fin (boundaryCount D.incident k)) :
    Set (D.piece k) :=
  (Subtype.val : D.piece k → S.val.carrier) ⁻¹' bank D.collars (T.cuffLabel i).val

private theorem cutBank_preconnected (T : PieceMesh D k) (i : Fin (boundaryCount D.incident k)) :
    IsPreconnected (cutBank T i) ∧ (cutBank T i).Nonempty := by
  let q := (T.cuffLabel i).val
  let f (θ : UnitAddCircle) := (D.collars.chart q.1 (CutTopologyTruncation.signedRadius q.2, θ)).val
  have hf : Continuous f := continuous_subtypeVal.comp ((D.collars.chart q.1).continuous.comp
    (continuous_const.prodMk continuous_id))
  have hsub : range f ⊆ D.piece k := by
    intro x hx
    have h : x ∈ D.piece k \ interior (D.piece k) := by
      rw [D.pieceBoundary k]
      exact mem_iUnion.mpr ⟨T.cuffLabel i, hx⟩
    exact h.1
  let F (θ : UnitAddCircle) : D.piece k := ⟨f θ, hsub (mem_range_self θ)⟩
  have he : range F = cutBank T i := by
    ext x
    constructor
    · rintro ⟨θ, rfl⟩
      exact mem_range_self θ
    · rintro ⟨θ, hθ⟩
      exact ⟨θ, Subtype.ext hθ⟩
  rw [← he]
  exact ⟨isPreconnected_range (hf.subtype_mk _), ⟨F 0, mem_range_self 0⟩⟩

private theorem modelBank_nonempty (i : Fin 4) : (modelBank i).Nonempty := by
  obtain ⟨p, hp⟩ : (sphere (modelCenter i) (modelRadius i)).Nonempty :=
    NormedSpace.sphere_nonempty.mpr (radius_pos i).le
  have h := model_bank_closure_of_open isOpen_univ hp (mem_univ p)
  have hsub : (univ : Set Plane) ∩ interior fourHoledRegion ⊆ fourHoledRegion :=
    inter_subset_right.trans interior_subset
  exact ⟨⟨p, closure_minimal hsub model_compact.isClosed h⟩, hp⟩

private theorem modelBank_disjoint : Pairwise (fun i j : Fin 4 =>
    Disjoint (modelBank i) (modelBank j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro p hi hj
  have h := bank_mem_other_germ hij (show p.val ∈ sphere (modelCenter i) (modelRadius i) from hi)
  have he : dist p.val (modelCenter j) = modelRadius j := mem_sphere.mp hj
  by_cases hj₀ : j = 0
  · rw [modelGerm, if_pos hj₀] at h
    exact (mem_ball.mp h).ne he
  · rw [modelGerm, if_neg hj₀] at h
    exact h (mem_closedBall.mpr he.le)

private theorem exists_modelBank_of_preconnected {s : Set fourHoledRegion}
    (hs : IsPreconnected s) (hn : s.Nonempty) (hc : s ⊆ ⋃ j, modelBank j) :
    ∃ j, s ⊆ modelBank j := by
  classical
  obtain ⟨p, hp⟩ := hn
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hc hp)
  let U := modelBank j
  let V := ⋃ a : {a : Fin 4 // a ≠ j}, modelBank a.val
  have hclosed (a : Fin 4) : IsClosed (modelBank a) := isClosed_sphere.preimage continuous_subtypeVal
  have hV : IsClosed V := isClosed_iUnion_of_finite fun a => hclosed a.val
  have hd : Disjoint U V := disjoint_iUnion_right.mpr fun a => modelBank_disjoint (Ne.symm a.property)
  have hsub : s ⊆ U ∪ V := by
    intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hc hx)
    by_cases he : a = j
    · subst a
      exact Or.inl ha
    · exact Or.inr (mem_iUnion.mpr ⟨⟨a, he⟩, ha⟩)
  have hemp : s ∩ (U ∩ V) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro x ⟨_, hx, hy⟩
    exact disjoint_left.mp hd hx hy
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hs U V (hclosed j) hV hsub hemp with h | h
  · exact ⟨j, h⟩
  · exact (disjoint_left.mp hd hj (h hp)).elim

private theorem image_banks_cover (T : PieceMesh D k) (E : D.piece k ≃ₜ fourHoledRegion)
    (p : fourHoledRegion) :
    (∃ i, p ∈ E '' cutBank T i) ↔ ∃ j, p ∈ modelBank j := by
  have h := E.coe_apply_mem_interior_iff (E := Plane) (F := Plane) rfl (E.symm p)
  rw [E.apply_symm_apply] at h
  rw [← not_mem_interior_iff_mem_bank]
  have hcut := TorusTwoHoledCutFourBankComparison.mem_boundary_iff T (E.symm p)
  constructor
  · rintro ⟨i, z, hz, he⟩ hp
    have h' : (E.symm p).val ∈ bank D.collars (T.cuffLabel i).val := by
      rw [← he, E.symm_apply_apply]
      exact hz
    exact (hcut.mpr ⟨i, h'⟩) (h.mp hp)
  · intro hp
    obtain ⟨i, hi⟩ := hcut.mp (fun hs => hp (h.mpr hs))
    exact ⟨i, E.symm p, hi, E.apply_symm_apply p⟩

/-- Any compact comparison supplies the signed bank labels. The
interior correspondence comes from invariance of domain. Connectedness
and the two four-bank covers then give the exact individual images. -/
theorem exists_labels_of_compact_comparison (T : PieceMesh D k)
    (hb : boundaryCount D.incident k = 4) (E : D.piece k ≃ₜ fourHoledRegion) :
    ∃ label : Fin (boundaryCount D.incident k) ≃ Fin 4,
      ∀ i, E '' ((Subtype.val : D.piece k → S.val.carrier) ⁻¹'
        bank D.collars (T.cuffLabel i).val) = modelBank (label i) := by
  classical
  have hassign (i : Fin (boundaryCount D.incident k)) : ∃ j, E '' cutBank T i ⊆ modelBank j := by
    obtain ⟨hcon, hn⟩ := cutBank_preconnected T i
    apply exists_modelBank_of_preconnected (hcon.image E E.continuous.continuousOn) (hn.image E)
    intro x hx
    exact mem_iUnion.mpr ((image_banks_cover T E x).mp ⟨i, hx⟩)
  choose label hlabel using hassign
  have hread {p : fourHoledRegion} {i : Fin (boundaryCount D.incident k)} {j : Fin 4}
      (hi : p ∈ E '' cutBank T i) (hj : p ∈ modelBank j) : label i = j := by
    by_contra hn
    exact disjoint_left.mp (modelBank_disjoint hn) (hlabel i hi) hj
  have honto : Surjective label := by
    intro j
    obtain ⟨p, hp⟩ := modelBank_nonempty j
    obtain ⟨i, hi⟩ := (image_banks_cover T E p).mpr ⟨j, hp⟩
    exact ⟨i, hread hi hp⟩
  have hinj : Injective label := (Finite.injective_iff_surjective_of_equiv (finCongr hb)).mpr honto
  refine ⟨Equiv.ofBijective label ⟨hinj, honto⟩, fun i => subset_antisymm (hlabel i) ?_⟩
  intro p hp
  change p ∈ modelBank (label i) at hp
  obtain ⟨j, hj⟩ := (image_banks_cover T E p).mpr ⟨label i, hp⟩
  exact hinj (hread hj hp) ▸ hj

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankLabels
