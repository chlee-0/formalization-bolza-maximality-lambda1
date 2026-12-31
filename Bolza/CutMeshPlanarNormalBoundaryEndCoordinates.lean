/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalCuffIndex
public import Bolza.CutMeshPlanarNormalEndpoint
public import Bolza.CutMeshPlanarNormalBridgeRim
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalBoundaryEndCoordinates

open Set Topology
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshIncidenceCounts
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityCount PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open CutMeshPlanarNormalCuffIndex CutMeshPlanarNormalEndpoint CutMeshPlanarNormalBridgeRim

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

/-- The unpaired endpoint occurrences left on the labelled cuffs. -/
abbrev CuffEnd (M : SurfaceMesh v e f b) (removed : Finset (Fin e)) :=
  {x : RimEnd M removed // endLabel x ∈ M.boundaryEdges}

theorem exists_unique_boundary_slot (D : DualTree M Finset.univ removed) {a : Fin e}
    (ha : a ∈ M.boundaryEdges) :
    ∃! s : RetainedSlot M removed, slotLabel s = a := by
  have hn := (Finset.mem_sdiff.mp (boundary_subset_after_dualTree D ha)).2
  have hc : (edgeSlots M.faceEdge a).card = 1 := by
    rw [M.slotCount, if_pos ha]
  obtain ⟨p, hp, hu⟩ := Finset.card_eq_one_iff_existsUnique.mp hc
  have hlabel := (mem_edgeSlots M.faceEdge a p).mp hp
  let s : RetainedSlot M removed := ⟨p, fun h => hn (by
    rw [← hlabel]
    exact h)⟩
  exact ⟨s, hlabel, fun t ht =>
    Subtype.ext (hu t.val ((mem_edgeSlots M.faceEdge a t.val).mpr ht))⟩

private theorem exists_cuff_parameter_order (R : CellRealization K M) (p : BoundaryIndex M) :
    ∃ Q : Equiv.Perm (Fin 2), ∀ k,
      R.edgeCorner (cuffIndexEdge M p) (Q k) =
        cuffIndexVertex M (if k = 0 then p else nextCuffIndex M p) := by
  have h := (R.edgeEnds (cuffIndexEdge M p)).symm.trans (cuffIndexEdge_ends M p)
  have hzero : ∀ k : Fin 2, k = 0 ∨ k = 1 := by
    intro k
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hne : (1 : Fin 2) ≠ 0 := by decide +kernel
  rcases Sym2.eq_iff.mp h with h | h
  · refine ⟨Equiv.refl _, fun k => ?_⟩
    rcases hzero k with rfl | rfl
    · simpa only [Equiv.refl_apply, if_pos rfl, if_true] using h.1
    · simpa only [Equiv.refl_apply, if_neg hne] using h.2
  · refine ⟨Equiv.swap 0 1, fun k => ?_⟩
    rcases hzero k with rfl | rfl
    · simpa only [Equiv.swap_apply_left, if_pos rfl, if_true] using h.2
    · simpa only [Equiv.swap_apply_right, if_neg hne] using h.1

/-- Identify each cuff endpoint with the starting or finishing occurrence of
a labelled cuff edge. The two flags are distinct even for a one-edge cuff. -/
theorem exists_cuff_end_coordinates (R : CellRealization K M) (D : DualTree M Finset.univ removed) :
    ∃ E : (BoundaryIndex M × Fin 2) ≃ CuffEnd M removed, ∀ p k,
      endVertex R (E (p, k)).val = cuffIndexVertex M (if k = 0 then p else nextCuffIndex M p) := by
  classical
  have hs (p : BoundaryIndex M) : ∃ s : RetainedSlot M removed,
      slotLabel s = cuffIndexEdge M p ∧ ∀ t, slotLabel t = cuffIndexEdge M p → t = s :=
    exists_unique_boundary_slot D (cuffIndexEdge_mem M p)
  choose s hs hu using hs
  choose Q hQ using (fun p => exists_cuff_parameter_order R p)
  let F (x : BoundaryIndex M × Fin 2) : CuffEnd M removed :=
    ⟨(s x.1, Q x.1 x.2), by
      change slotLabel (s x.1) ∈ M.boundaryEdges
      rw [hs x.1]
      exact cuffIndexEdge_mem M x.1⟩
  have hinj : Function.Injective F := by
    rintro ⟨p, i⟩ ⟨q, j⟩ h
    have hl : slotLabel (s p) = slotLabel (s q) :=
      congrArg (fun x : CuffEnd M removed => endLabel x.val) h
    have hp : p = q := cuffIndexEdge_injective M ((hs p).symm.trans (hl.trans (hs q)))
    subst q
    have hj : Q p i = Q p j := congrArg (fun x : CuffEnd M removed => x.val.2) h
    exact congrArg (fun k : Fin 2 => (p, k)) ((Q p).injective hj)
  have hsurj : Function.Surjective F := by
    intro x
    obtain ⟨i, j, hj⟩ := (M.boundaryCover _).mp x.property
    let p : BoundaryIndex M := ⟨i, j⟩
    obtain ⟨k, hk⟩ := (Q p).surjective x.val.2
    have hslot : x.val.1 = s p := hu p x.val.1 hj.symm
    exact ⟨(p, k), Subtype.ext (Prod.ext hslot.symm hk)⟩
  refine ⟨Equiv.ofBijective F ⟨hinj, hsurj⟩, fun p k => ?_⟩
  change R.edgeCorner (slotLabel (s p)) (Q p k) =
    cuffIndexVertex M (if k = 0 then p else nextCuffIndex M p)
  rw [hs p]
  exact hQ p k

end Bolza.CutMeshPlanarNormalBoundaryEndCoordinates
