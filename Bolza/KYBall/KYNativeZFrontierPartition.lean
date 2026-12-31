/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.S33PsiIntervalArithmetic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! Correctness of the closed dyadic subdivisions used by the KY cover. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierPartition

open Set
open S33PsiIntervalArithmetic (Box SplitTree)

def coordinates (u v : ℝ) : Fin 3 → ℝ := ![u, v, 0]

def rootBox (i : Fin 4) (j : Fin 2) : Box :=
  ![⟨(i.val : ℚ) / 4, (i.val + 1 : ℚ) / 4⟩,
    ⟨(j.val : ℚ) / 2, (j.val + 1 : ℚ) / 2⟩, ⟨0, 0⟩]

/-- Every leaf is tested on a rectangle. No disk condition is used in the
coverage of the arc parameter and the second coordinate. -/
def AllLeaves (ok : Box → Prop) (b : Box) : SplitTree → Prop
  | .leaf => ok b
  | .bisect i left right =>
    AllLeaves ok (b.half i true) left ∧ AllLeaves ok (b.half i false) right

theorem exists_leaf {ok : Box → Prop} (t : SplitTree) (b : Box) {p : Fin 3 → ℝ}
    (hp : b.Contains p) (h : AllLeaves ok b t) : ∃ cell, ok cell ∧ cell.Contains p := by
  induction t generalizing b with
  | leaf => exact ⟨b, h, hp⟩
  | bisect i left right ihL ihR =>
    rcases Box.halves_cover hp i with hl | hr
    · exact ihL (b.half i true) hl h.1
    · exact ihR (b.half i false) hr h.2

private theorem quarters_cover {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ i : Fin 4, (i.val : ℝ) / 4 ≤ u ∧ u ≤ (i.val + 1 : ℝ) / 4 := by
  by_cases h₁ : u ≤ 1 / 2
  · by_cases h₂ : u ≤ 1 / 4
    · exact ⟨0, by norm_num; exact hu.1, by norm_num; exact h₂⟩
    · exact ⟨1, by norm_num; exact le_of_not_ge h₂, by norm_num; exact h₁⟩
  · by_cases h₃ : u ≤ 3 / 4
    · exact ⟨2, by norm_num; exact le_of_not_ge h₁, by norm_num; exact h₃⟩
    · exact ⟨3, by norm_num; exact le_of_not_ge h₃, by norm_num; exact hu.2⟩

private theorem halves_cover {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    ∃ j : Fin 2, (j.val : ℝ) / 2 ≤ v ∧ v ≤ (j.val + 1 : ℝ) / 2 := by
  by_cases h : v ≤ 1 / 2
  · exact ⟨0, by norm_num; exact hv.1, by norm_num; exact h⟩
  · exact ⟨1, by norm_num; exact le_of_not_ge h, by norm_num; exact hv.2⟩

theorem exists_root {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    ∃ i j, (rootBox i j).Contains (coordinates u v) := by
  obtain ⟨i, hi⟩ := quarters_cover hu
  obtain ⟨j, hj⟩ := halves_cover hv
  refine ⟨i, j, ?_⟩
  intro k
  fin_cases k
  · simpa [rootBox, coordinates, S33PsiIntervalArithmetic.Interval.Contains] using hi
  · simpa [rootBox, coordinates, S33PsiIntervalArithmetic.Interval.Contains] using hj
  · norm_num [rootBox, coordinates, S33PsiIntervalArithmetic.Interval.Contains]

theorem square_covered {ok : Box → Prop} (trees : Fin 4 → Fin 2 → SplitTree)
    (h : ∀ i j, AllLeaves ok (rootBox i j) (trees i j))
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    ∃ cell, ok cell ∧ cell.Contains (coordinates u v) := by
  obtain ⟨i, j, hContain⟩ := exists_root hu hv
  exact exists_leaf (trees i j) (rootBox i j) hContain (h i j)

end Bolza.KYBall.KYNativeZFrontierPartition

#print axioms Bolza.KYBall.KYNativeZFrontierPartition.square_covered
