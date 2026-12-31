/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.UnbranchedChart

@[expose] public section
noncomputable section
namespace Bolza.UnbranchedTrial
open Complex
open scoped ContDiff

def radicand (z : ℂ) : ℝ :=
  (1 - BranchTrial.sphereX z ^ 2) * (1 - BranchTrial.sphereY z ^ 2) * (1 - BranchTrial.sphereZ z ^ 2)

theorem axis_factors (z : ℂ) :
    1 - BranchTrial.sphereX z ^ 2 = normSq (z - 1) * normSq (z + 1) / (1 + normSq z) ^ 2 ∧
    1 - BranchTrial.sphereY z ^ 2 = normSq (z - I) * normSq (z + I) / (1 + normSq z) ^ 2 ∧
    1 - BranchTrial.sphereZ z ^ 2 = 4 * normSq z / (1 + normSq z) ^ 2 := by
  have hd : 1 + normSq z ≠ 0 := ne_of_gt (by linarith [BranchTrial.normSq_nonneg z])
  refine ⟨?_, ?_, ?_⟩
  all_goals dsimp only [BranchTrial.sphereX, BranchTrial.sphereY, BranchTrial.sphereZ]
  all_goals field_simp [hd]
  all_goals simp only [normSq_apply, sub_re, sub_im, add_re, add_im, one_re, one_im, I_re, I_im]
  all_goals ring

theorem offset_nonzero (z r : ℂ) (hp : z ^ 5 - z ≠ 0) (hr : r ^ 5 - r = 0) : z - r ≠ 0 := by
  intro h
  exact hp (by rw [sub_eq_zero.mp h]; exact hr)

theorem radicand_pos (z : ℂ) (hp : z ^ 5 - z ≠ 0) : 0 < radicand z := by
  have hn0 : 0 < normSq z := Complex.normSq_pos.mpr (by intro h; apply hp; rw [h]; norm_num)
  have hn1 : 0 < normSq (z - 1) := Complex.normSq_pos.mpr (offset_nonzero z 1 hp (by norm_num))
  have hnm1 : 0 < normSq (z + 1) := by
    simpa only [sub_neg_eq_add] using
      Complex.normSq_pos.mpr (offset_nonzero z (-1) hp (by norm_num))
  have hnI : 0 < normSq (z - I) :=
    Complex.normSq_pos.mpr (offset_nonzero z I hp (by norm_num [pow_succ, I_mul_I]))
  have hnmI : 0 < normSq (z + I) := by
    simpa only [sub_neg_eq_add] using
      Complex.normSq_pos.mpr (offset_nonzero z (-I) hp (by norm_num [pow_succ, I_mul_I]))
  have hd : 0 < (1 + normSq z) ^ 2 := sq_pos_of_pos (by linarith)
  obtain ⟨hX, hY, hZ⟩ := axis_factors z
  unfold radicand
  rw [hX, hY, hZ]
  exact mul_pos (mul_pos (div_pos (mul_pos hn1 hnm1) hd) (div_pos (mul_pos hnI hnmI) hd))
    (div_pos (mul_pos (by norm_num) hn0) hd)

theorem smooth_radicand : ContDiff ℝ ω radicand :=
  ((contDiff_const.sub (BranchTrial.smooth_coordinates.1.pow 2)).mul
    (contDiff_const.sub (BranchTrial.smooth_coordinates.2.1.pow 2))).mul
    (contDiff_const.sub (BranchTrial.smooth_coordinates.2.2.pow 2))

theorem smooth_beta (z : ℂ) (hp : z ^ 5 - z ≠ 0) : ContDiffAt ℝ ω BranchTrial.betaSphere z :=
  smooth_radicand.contDiffAt.sqrt (ne_of_gt (radicand_pos z hp))

theorem beta_pos (z : ℂ) (hp : z ^ 5 - z ≠ 0) : 0 < BranchTrial.betaSphere z :=
  Real.sqrt_pos.2 (radicand_pos z hp)

theorem beta_zero_iff (z : ℂ) : BranchTrial.betaSphere z = 0 ↔ z ^ 5 - z = 0 := by
  constructor
  · intro hb
    by_contra hp
    exact (ne_of_gt (beta_pos z hp)) hb
  · intro hp
    rcases FiniteBranch.branch_values z hp with h | h | h | h | h
    all_goals subst z
    all_goals norm_num [BranchTrial.betaSphere, BranchTrial.sphereX, BranchTrial.sphereY,
      BranchTrial.sphereZ, normSq_apply]

/-- Real analyticity of the actual source trial in the base coordinate off the branch values. -/
theorem smooth_base_trial {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ) (c : J → Fin 2)
    (z : ℂ) (hp : z ^ 5 - z ≠ 0) :
    ContDiffAt ℝ ω (fun x : ℂ => BranchChart.affineTrial s coef a b c (x, 0)) z := by
  have hx : ContDiff ℝ ω (fun x : ℂ => 3 * BranchTrial.sigma4 x - 2) :=
    (contDiff_const.mul BranchTrial.smooth_invariants.1).sub contDiff_const
  have hy : ContDiff ℝ ω (fun x : ℂ => 54 * BranchTrial.sigma6 x - 1) :=
    (contDiff_const.mul BranchTrial.smooth_invariants.2).sub contDiff_const
  apply ContDiffAt.sum
  intro j hj
  have ht : ContDiffAt ℝ ω (fun x : ℂ => (3 * BranchTrial.sigma4 x - 2) ^ a j *
      (54 * BranchTrial.sigma6 x - 1) ^ b j * BranchTrial.betaSphere x ^ (c j : ℕ)) z :=
    ((hx.contDiffAt.pow (a j)).mul (hy.contDiffAt.pow (b j))).mul ((smooth_beta z hp).pow (c j : ℕ))
  exact contDiffAt_const.mul ht

theorem nonzero_on_domain (b z : ℂ) (hz : z ∈ UnbranchedChart.baseDomain b) : z ^ 5 - z ≠ 0 := by
  intro h
  exact (slitPlane_ne_zero hz) (by rw [h]; simp)

theorem smooth_trial_in_chart {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ) (c : J → Fin 2)
    (v z : ℂ) (hz : z ∈ UnbranchedChart.baseDomain v) :
    ContDiffAt ℝ ω (fun x : ℂ => BranchChart.affineTrial s coef a b c (UnbranchedChart.parametrization v x)) z :=
  smooth_base_trial s coef a b c z (nonzero_on_domain v z hz)

/-- Nonzero analytic test on the same actual curve chart centered at x=2. -/
theorem model : BranchTrial.betaSphere (2 : ℂ) = 12 / 25 ∧
    ContDiffAt ℝ ω BranchTrial.betaSphere (2 : ℂ) := by
  constructor
  · unfold BranchTrial.betaSphere BranchTrial.sphereX BranchTrial.sphereY BranchTrial.sphereZ
    norm_num [normSq_apply]
    rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12),
      show (625 : ℝ) = 25 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 25)]
  · exact smooth_beta 2 (by norm_num)

end Bolza.UnbranchedTrial
