/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalRimEndpoints

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedSlotFibres

open Set Topology Function Convexity
open CutMeshBase CutMeshCellRealization CutMeshDualTree
open CutMeshEqualityPantsDisk CutMeshEqualityPantsEdgeInterval CutMeshEqualityPantsTreeMarks
open CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalEndpoint

variable {Y S : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

private theorem endpoint_parameter {t : unitInterval} (ht : t = 0 ∨ t = 1) :
    ∃ j : Fin 2, t = edgeInterval (StdSimplex.single j) :=
  ht.elim (fun h => ⟨0, h.trans edgeInterval_single_zero.symm⟩)
    (fun h => ⟨1, h.trans edgeInterval_single_one.symm⟩)

/-- The contact tests for the marked slots imply the exact fibres of
their disjoint union. Different slots can meet only at their cut endpoints. -/
theorem cutSide_fibres_of_marked_slots (R : CellRealization K M)
    (D : DualTree M Finset.univ removed)
    (a : RetainedSlot M removed → unitInterval → S)
    (ha : ∀ p, Injective (a p))
    (hsep : ∀ p q, p ≠ q → ∀ s t, s ≠ 0 → s ≠ 1 → a p s ≠ a q t)
    (hend : ∀ (p q : RetainedSlot M removed) (i j : Fin 2),
      endPoint R (p, i) = endPoint R (q, j) ↔
        a p (edgeInterval (StdSimplex.single i)) = a q (edgeInterval (StdSimplex.single j)))
    (p q : RetainedSlot M removed) (s t : unitInterval) :
    cutSide R removed p.val (edgeInterval.symm s) = cutSide R removed q.val (edgeInterval.symm t) ↔
      a p s = a q t := by
  by_cases hpq : p = q
  · subst q
    have hi := (cutSide_closedEmbedding R D p.val).injective.comp edgeInterval.symm.injective
    exact ⟨fun h => congrArg (a p) (hi h),
      fun h => congrArg (fun u => cutSide R removed p.val (edgeInterval.symm u)) (ha p h)⟩
  · have endpoint_of_contact (p q : RetainedSlot M removed) (s t : unitInterval)
        (hne : p ≠ q)
        (h : cutSide R removed p.val (edgeInterval.symm s) =
          cutSide R removed q.val (edgeInterval.symm t) ∨ a p s = a q t) : s = 0 ∨ s = 1 := by
      by_cases h₀ : s = 0
      · exact Or.inl h₀
      by_cases h₁ : s = 1
      · exact Or.inr h₁
      rcases h with h | h
      · exact (hne (Subtype.ext (cutSide_open_disjoint R p.property h₀ h₁ (edgeInterval.symm t) h))).elim
      · exact (hsep p q hne s t h₀ h₁ h).elim
    have labels (h : cutSide R removed p.val (edgeInterval.symm s) =
        cutSide R removed q.val (edgeInterval.symm t) ∨ a p s = a q t) :
        ∃ (i j : Fin 2), s = edgeInterval (StdSimplex.single i) ∧
          t = edgeInterval (StdSimplex.single j) := by
      obtain ⟨i, hi⟩ := endpoint_parameter (endpoint_of_contact p q s t hpq h)
      obtain ⟨j, hj⟩ := endpoint_parameter
        (endpoint_of_contact q p t s (Ne.symm hpq) (h.imp Eq.symm Eq.symm))
      exact ⟨i, j, hi, hj⟩
    constructor
    · intro h
      obtain ⟨i, j, hi, hj⟩ := labels (Or.inl h)
      rw [hi, hj]
      apply (hend p q i j).mp
      simpa only [hi, hj, edgeInterval.symm_apply_apply, endPoint] using h
    · intro h
      obtain ⟨i, j, hi, hj⟩ := labels (Or.inr h)
      have he := (hend p q i j).mpr (by simpa only [hi, hj] using h)
      simpa only [hi, hj, edgeInterval.symm_apply_apply, endPoint] using he

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedSlotFibres
