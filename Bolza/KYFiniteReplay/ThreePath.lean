/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.KYFiniteReplay.FoldDistance
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.ThreePath

open Real FoldDistance
open scoped BigOperators

/-- The three cyclic crossings for the near offsets. -/
def costs (C a v : Fin 3 → ℝ) : ℝ :=
  ∑ i, distance (C i) (a i * v i) (a (i + 1) * v (i + 1))

private theorem sum_cyclic (f : Fin 3 → ℝ) :
    (∑ i, f (i + 1)) = ∑ i, f i := by
  simp only [Fin.sum_univ_three]
  change f 1 + f 2 + f 0 = f 0 + f 1 + f 2
  ring

/-- Each cuff appears twice in the cyclic crossings. Its offset change
is at most half of its half-length change at each crossing. -/
theorem necessary_at_lower_lengths {C R a A v : Fin 3 → ℝ}
    (hC : ∀ i, 1 ≤ C i) (hCR : ∀ i, C i ≤ R i) (hA : A ≤ a)
    (hv : ∀ i, 0 ≤ v i) (hv' : ∀ i, v i ≤ 1 / 2)
    (h : (∑ i, a i) ≤ costs C a v) : (∑ i, A i) ≤ costs R A v := by
  let d (i : Fin 3) := (a i - A i) * v i
  have hd (i : Fin 3) : |a i * v i - A i * v i| = d i := by
    rw [← sub_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (hA i)) (hv i))]
  have hStep (i : Fin 3) :
      distance (C i) (a i * v i) (a (i + 1) * v (i + 1)) ≤
        distance (R i) (A i * v i) (A (i + 1) * v (i + 1)) + d i + d (i + 1) := by
    refine (distance_le_of_seam_le (hC i) (hCR i) _ _).trans ?_
    simpa only [hd] using distance_le_add_offsets ((hC i).trans (hCR i))
      (A i * v i) (A (i + 1) * v (i + 1)) (a i * v i) (a (i + 1) * v (i + 1))
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hStep i)
  simp only [Finset.sum_add_distrib, sum_cyclic] at hSum
  have hTwice : 2 * (∑ i, d i) ≤ (∑ i, a i) - ∑ i, A i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := mul_le_mul_of_nonneg_left (hv' i) (sub_nonneg.mpr (hA i))
    dsimp only [d]
    linarith only [hi]
  unfold costs at h ⊢
  linarith only [h, hSum, hTwice]

private theorem cosh_secant (x y t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    cosh ((1 - t) * x + t * y) ≤ (1 - t) * cosh x + t * cosh y := by
  have hp := convexOn_exp.2 (x := x) (y := y) (Set.mem_univ _) (Set.mem_univ _)
    (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t)
  have hn := convexOn_exp.2 (x := -x) (y := -y) (Set.mem_univ _) (Set.mem_univ _)
    (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at hp hn
  rw [show (1 - t) * -x + t * -y = -((1 - t) * x + t * y) by ring] at hn
  rw [cosh_eq, cosh_eq x, cosh_eq y]
  linear_combination (hp + hn) / 2

private theorem cosh_mean_three (x y z : ℝ) :
    3 * cosh ((x + y + z) / 3) ≤ cosh x + cosh y + cosh z := by
  have h₂ := cosh_secant x y (1 / 2) (by norm_num) (by norm_num)
  have h₃ := cosh_secant ((x + y) / 2) z (1 / 3) (by norm_num) (by norm_num)
  rw [show (1 - (1 / 2 : ℝ)) * x + 1 / 2 * y = (x + y) / 2 by ring] at h₂
  rw [show (1 - (1 / 3 : ℝ)) * ((x + y) / 2) + 1 / 3 * z = (x + y + z) / 3 by ring] at h₃
  linarith only [h₂, h₃]

/-- Real three-path exclusion at the lower half-lengths and upper
absolute twist bounds. -/
theorem excludes {R A v h : Fin 3 → ℝ} (hR : ∀ i, 1 ≤ R i)
    (hA : ∀ i, 0 ≤ A i) (hv : ∀ i, 0 ≤ v i) (hvh : v ≤ h)
    (hNecessary : (∑ i, A i) ≤ costs R A v)
    (hTest : (∑ i, argument (R i) (A i * h i) (A (i + 1) * h (i + 1))) <
      3 * cosh ((∑ i, A i) / 3)) : False := by
  let b (i : Fin 3) := distance (R i) (A i * v i) (A (i + 1) * v (i + 1))
  have hnonneg : 0 ≤ (∑ i, A i) / 3 := div_nonneg (Finset.sum_nonneg fun i _ => hA i) (by norm_num)
  have hMeans : (∑ i, A i) / 3 ≤ (∑ i, b i) / 3 :=
    div_le_div_of_nonneg_right hNecessary (by norm_num)
  have hCos : cosh ((∑ i, A i) / 3) ≤ cosh ((∑ i, b i) / 3) :=
    cosh_le_cosh.mpr (by
      simpa only [abs_of_nonneg hnonneg, abs_of_nonneg (hnonneg.trans hMeans)] using hMeans)
  have hJensen : 3 * cosh ((∑ i, b i) / 3) ≤ ∑ i, cosh (b i) := by
    simpa only [Fin.sum_univ_three] using cosh_mean_three (b 0) (b 1) (b 2)
  have hUpper : (∑ i, cosh (b i)) ≤ ∑ i, argument (R i) (A i * h i) (A (i + 1) * h (i + 1)) := by
    apply Finset.sum_le_sum
    intro i _
    dsimp only [b]
    rw [cosh_distance (hR i)]
    unfold argument
    have hn (j : Fin 3) : 0 ≤ A j * v j := mul_nonneg (hA j) (hv j)
    have hl (j : Fin 3) : A j * v j ≤ A j * h j := mul_le_mul_of_nonneg_left (hvh j) (hA j)
    have hc (j : Fin 3) : cosh (A j * v j) ≤ cosh (A j * h j) := cosh_le_cosh.mpr (by
      simpa only [abs_of_nonneg (hn j), abs_of_nonneg ((hn j).trans (hl j))] using hl j)
    have hs (j : Fin 3) : sinh (A j * v j) ≤ sinh (A j * h j) := sinh_le_sinh.mpr (hl j)
    have hr := zero_le_one.trans (hR i)
    exact add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left (hc i) hr) (hc (i + 1)) (cosh_pos _).le
        (mul_nonneg hr (cosh_pos _).le))
      (mul_le_mul (hs i) (hs (i + 1)) (sinh_nonneg_iff.mpr (hn (i + 1)))
        (sinh_nonneg_iff.mpr ((hn i).trans (hl i))))
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hCos (by norm_num : (0 : ℝ) ≤ 3)).trans
    (hJensen.trans hUpper))) hTest

end Bolza.KYFiniteReplay.ThreePath

#print axioms Bolza.KYFiniteReplay.ThreePath.necessary_at_lower_lengths
#print axioms Bolza.KYFiniteReplay.ThreePath.excludes
