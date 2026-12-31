/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshCellRealization
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSimplexSides

open Set Convexity CutMeshCellRealization

theorem sideCorner_injective (i : Fin 3) : Function.Injective (sideCorner i) := by
  fin_cases i <;> intro a b h <;> fin_cases a <;> fin_cases b <;> simp_all [sideCorner]

private theorem missingCorner (i : Fin 3) : i + 2 ∉ range (sideCorner i) := by
  rintro ⟨j, hj⟩
  fin_cases i <;> fin_cases j <;> simp_all [sideCorner]

theorem side_weight_zero (i : Fin 3) (s : EdgeDomain) :
    (StdSimplex.map (sideCorner i) s).weights (i + 2) = 0 :=
  Finsupp.mapDomain_of_notMem_range s.weights _ (missingCorner i)

theorem side_map_injective (i : Fin 3) :
    Function.Injective (StdSimplex.map (R := ℝ) (sideCorner i)) := by
  intro a b h
  apply StdSimplex.ext
  ext j
  have hj := congrArg (fun z : FaceDomain => z.weights (sideCorner i j)) h
  simpa only [StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective
    (sideCorner_injective i)] using hj

private theorem cyclic_weights (t : FaceDomain) (i : Fin 3) :
    t.weights i + t.weights (i + 1) + t.weights (i + 2) = 1 := by
  have ht := t.total_of_fintype
  rw [Fin.sum_univ_three] at ht
  fin_cases i
  · exact ht
  · change t.weights 1 + t.weights 2 + t.weights 0 = 1
    linarith only [ht]
  · change t.weights 2 + t.weights 0 + t.weights 1 = 1
    linarith only [ht]

/-- Every point with zero weight on the missing corner has the exact side
parameter in the corresponding standard edge. -/
theorem exists_side_parameter (t : FaceDomain) (i : Fin 3) (h : t.weights (i + 2) = 0) :
    ∃ s : EdgeDomain, StdSimplex.map (sideCorner i) s = t := by
  have ht : t.weights i + t.weights (i + 1) = 1 := by
    simpa only [h, add_zero] using cyclic_weights t i
  refine ⟨StdSimplex.duple 0 1 (t.weights_nonneg i) (t.weights_nonneg (i + 1)) ht, ?_⟩
  rw [StdSimplex.map_duple]
  apply StdSimplex.ext
  ext j
  fin_cases i <;> fin_cases j <;>
    simp_all [sideCorner, StdSimplex.duple, Finsupp.single_apply]

theorem face_positive_or_side (t : FaceDomain) :
    t ∈ positiveWeights ∨ ∃ (i : Fin 3) (s : EdgeDomain), t = StdSimplex.map (sideCorner i) s := by
  by_cases h : t ∈ positiveWeights
  · exact Or.inl h
  right
  change ¬ ∀ j, 0 < t.weights j at h
  obtain ⟨j, hj⟩ := not_forall.mp h
  have hw : t.weights j = 0 := le_antisymm (le_of_not_gt hj) (t.weights_nonneg j)
  have he : (j + 1) + 2 = j := by fin_cases j <;> rfl
  obtain ⟨s, hs⟩ := exists_side_parameter t (j + 1) (by rw [he]; exact hw)
  exact ⟨j + 1, s, hs.symm⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSimplexSides
