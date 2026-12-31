/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutNativeSlotSupport
public import Bolza.TorusTwoHoledCutPhysicalReadout
public import Bolza.TorusTwoHoledCutAngularBankPartition
import all Bolza.TorusTwoHoledCutBankArcTopology

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutNumberedBankContainment

open Set Topology Convexity PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutCompatibleCore TorusTwoHoledCutMarkedClipping
open TorusTwoHoledCutLabelledFan TorusTwoHoledCutCoherentFaces TorusTwoHoledCutSimplexLabels
open TorusTwoHoledCutNumberedLeafReadout TorusTwoHoledCutNativeSlotSupport
open TorusTwoHoledCutPhysicalReadout TorusTwoHoledCutBankCoordinates
open TorusTwoHoledCutAngularBankPartition TorusTwoHoledCutBankArcTopology
open TorusSideHandleAffineSlots
open scoped UpperHalfPlane

private theorem stays_in_closed_bank {Y : Type} [TopologicalSpace Y] {U V S : Set Y}
    (hU : IsClosed U) (hV : IsClosed V) (hUV : Disjoint U V)
    (hS : IsPreconnected S) (hsub : S ⊆ U ∪ V) (hmeet : (S ∩ U).Nonempty) :
    S ⊆ U := by
  intro x hx
  by_contra hxu
  obtain ⟨y, hy, hyu⟩ := hmeet
  have hopen : S ⊆ Vᶜ ∪ Uᶜ := by
    intro w hw
    rcases hsub hw with hwu | hwv
    · exact Or.inl (fun h => disjoint_left.mp hUV hwu h)
    · exact Or.inr (fun h => disjoint_left.mp hUV h hwv)
  obtain ⟨w, hw, hwv, hwu⟩ := hS Vᶜ Uᶜ hV.isOpen_compl hU.isOpen_compl hopen
    ⟨y, hy, fun h => disjoint_left.mp hUV hyu h⟩ ⟨x, hx, hxu⟩
  exact (hsub hw).elim hwu hwv

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {P : MarkedClipping c o} {d : ℕ} {C : CompatibleCore A}
variable {L : ClosedFaces C P d} {k : Fin C.core.count}

/-- An open slot meeting a physical bank belongs entirely to that bank.
The lifted cuff support fixes its cuff index, and connectedness of the
slot keeps its sign fixed even when both signs belong to one piece. -/
theorem sideSlot_stays_in_bank (H : Coherence L) (q : SideFace L k) (a : Fin 3)
    (i : Fin n × Bool) {s : EdgeDomain} (hs : s ∈ positiveWeights)
    (hb : (sideMap L k q (StdSimplex.map (sideCorner a) s)).val ∈ bank A i) :
    ∀ t : EdgeDomain, t ∈ positiveWeights →
      (sideMap L k q (StdSimplex.map (sideCorner a) t)).val ∈ bank A i := by
  obtain ⟨F, hF, hBank⟩ := exists_physical_readout C k
  let e : C(EdgeDomain, C.core.piece k) :=
    (sideMap L k q).comp ⟨StdSimplex.map (sideCorner a), StdSimplex.continuous_map (R := ℝ) _⟩
  have hread (t : EdgeDomain) : F (e t) = X.projection (nativeSlot (L.patch q.val) a t) :=
    sideMap_readout H q F hF (StdSimplex.map (sideCorner a) t)
  have hc : X.projection (nativeSlot (L.patch q.val) a s) ∈ range (c i.1).path := by
    rw [← hread s]
    exact (readout_mem_cuff_iff C.core k F hF hBank i.1 (e s)).mpr ⟨i.2, hb⟩
  have hcut (t : EdgeDomain) : ∃ b, (e t).val ∈ bank A (i.1, b) := by
    apply (readout_mem_cuff_iff C.core k F hF hBank i.1 (e t)).mp
    rw [hread t]
    exact nativeSlot_projects_into_cuff H q.val a hs i.1 hc t
  let S := (fun t : EdgeDomain => (e t).val) '' positiveWeights
  have hS : IsPreconnected S :=
    positive_edge_preconnected.image _ (continuous_subtype_val.comp e.continuous).continuousOn
  have hneq : i ≠ (i.1, !i.2) := by
    intro he
    have hn := congrArg Prod.snd he
    cases h : i.2 <;> simp [h] at hn
  have hClosed (j : Fin n × Bool) : IsClosed (bank A j) :=
    (isCompact_range (bankPoint_continuous A j)).isClosed
  have hsub : S ⊆ bank A i ∪ bank A (i.1, !i.2) := by
    rintro _ ⟨t, _, rfl⟩
    obtain ⟨b, hb'⟩ := hcut t
    by_cases hbi : b = i.2
    · have he : (i.1, b) = i := Prod.ext rfl hbi
      left
      rw [← he]
      exact hb'
    · have hnot (b b' : Bool) : b ≠ b' → b = !b' := by
        cases b <;> cases b' <;> simp
      right
      rw [← hnot b i.2 hbi]
      exact hb'
  have hmeet : (S ∩ bank A i).Nonempty := ⟨(e s).val, ⟨s, hs, rfl⟩, hb⟩
  intro t ht
  exact stays_in_closed_bank (hClosed i) (hClosed (i.1, !i.2)) (banks_disjoint A hneq)
    hS hsub hmeet ⟨t, ht, rfl⟩

theorem numbered_bank_saturation (H : Coherence L) {m : ℕ} (E : Fin m ≃ SideFace L k)
    (N : Numbering (fun j => sideMap L k (E j))) (q : Fin n × Bool) (a : Fin N.e)
    (h : (bankEdge N q a).Nonempty) :
    (Subtype.val : C.core.piece k → X.carrier) '' (edgeMap N a '' positiveWeights) ⊆ bank A q := by
  obtain ⟨θ, y, ⟨s, hs, rfl⟩, hθ⟩ := h
  have hb : (edgeMap N a s).val ∈ bank A q := ⟨θ, hθ.symm⟩
  let p := TorusTwoHoledCutSimplexLabels.representative N a
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  exact sideSlot_stays_in_bank H (E p.1) p.2 q hs hb t ht

end Bolza.TorusTwoHoledCutNumberedBankContainment
