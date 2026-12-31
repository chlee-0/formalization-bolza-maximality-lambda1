/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.FiniteBranch

@[expose] public section
noncomputable section
namespace Bolza.FiniteTrial
open Complex
open scoped ContDiff

/-- All four nonzero finite branch values, with real-axis roots first. -/
def root (i : Fin 4) : ℂ := ![1, -1, I, -I] i
def active (i : Fin 4) (z : ℂ) : ℝ := if i.val < 2 then BranchTrial.sphereX z else BranchTrial.sphereY z
def inactive (i : Fin 4) (z : ℂ) : ℝ := if i.val < 2 then BranchTrial.sphereY z else BranchTrial.sphereX z

def radial (i : Fin 4) (w : ℂ) : ℝ := normSq w / (1 + normSq (root i + w ^ 2))
def radicand (i : Fin 4) (w : ℂ) : ℝ := normSq (root i + w ^ 2 + root i) *
  (1 - inactive i (root i + w ^ 2) ^ 2) * (1 - BranchTrial.sphereZ (root i + w ^ 2) ^ 2)
def unitFactor (i : Fin 4) (w : ℂ) : ℝ := Real.sqrt (radicand i w)

theorem root_fourth (i : Fin 4) : root i ^ 4 = 1 := by
  fin_cases i <;> norm_num [root, pow_succ, I_mul_I]

theorem active_product (i : Fin 4) (z : ℂ) :
    (1 - BranchTrial.sphereX z ^ 2) * (1 - BranchTrial.sphereY z ^ 2) =
    (1 - active i z ^ 2) * (1 - inactive i z ^ 2) := by
  by_cases h : i.val < 2
  · simp [active, inactive, h]
  · simp only [active, inactive, h, if_false]
    ring

/-- The vanishing axis factor at every finite branch root becomes normSq(w)^2. -/
theorem active_factor (i : Fin 4) (w : ℂ) :
    1 - active i (root i + w ^ 2) ^ 2 = radial i w ^ 2 * normSq (root i + w ^ 2 + root i) := by
  have hd : 1 + normSq (root i + w ^ 2) ≠ 0 := ne_of_gt (by linarith [BranchTrial.normSq_nonneg (root i + w ^ 2)])
  fin_cases i <;> norm_num [root, active] at *
  all_goals dsimp [radial, root, BranchTrial.sphereX, BranchTrial.sphereY]
  all_goals field_simp [hd]
  all_goals simp only [normSq_apply, add_re, add_im, neg_re, neg_im, one_re, one_im, I_re, I_im,
    pow_two, mul_re, mul_im]
  all_goals ring

theorem radial_nonneg (i : Fin 4) (w : ℂ) : 0 ≤ radial i w :=
  div_nonneg (BranchTrial.normSq_nonneg w) (by linarith [BranchTrial.normSq_nonneg (root i + w ^ 2)])

theorem beta_factorization (i : Fin 4) (w : ℂ) :
    BranchTrial.betaSphere (root i + w ^ 2) = radial i w * unitFactor i w := by
  unfold BranchTrial.betaSphere
  rw [active_product i, active_factor]
  have he : radial i w ^ 2 * normSq (root i + w ^ 2 + root i) *
      (1 - inactive i (root i + w ^ 2) ^ 2) * (1 - BranchTrial.sphereZ (root i + w ^ 2) ^ 2) =
      radial i w ^ 2 * radicand i w := by unfold radicand; ring
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (radial_nonneg i w)]
  rfl

theorem radicand_zero (i : Fin 4) : radicand i 0 = 4 := by
  fin_cases i <;> norm_num [radicand, root, inactive, BranchTrial.sphereX, BranchTrial.sphereY,
    BranchTrial.sphereZ, normSq_apply]

theorem smooth_radial (i : Fin 4) : ContDiff ℝ ω (radial i) := by
  have hz : ContDiff ℝ ω (fun w : ℂ => root i + w ^ 2) := contDiff_const.add (contDiff_id.pow 2)
  exact BranchTrial.smooth_normSq.div (contDiff_const.add (BranchTrial.smooth_normSq.comp hz))
    (fun w => ne_of_gt (by linarith [BranchTrial.normSq_nonneg (root i + w ^ 2)]))

theorem smooth_radicand (i : Fin 4) : ContDiff ℝ ω (radicand i) := by
  have hz : ContDiff ℝ ω (fun w : ℂ => root i + w ^ 2) := contDiff_const.add (contDiff_id.pow 2)
  have hi : ContDiff ℝ ω (fun w : ℂ => inactive i (root i + w ^ 2)) := by
    by_cases h : i.val < 2
    · simpa only [inactive, if_pos h, Function.comp_def] using BranchTrial.smooth_coordinates.2.1.comp hz
    · simpa only [inactive, if_neg h, Function.comp_def] using BranchTrial.smooth_coordinates.1.comp hz
  exact ((BranchTrial.smooth_normSq.comp (hz.add contDiff_const)).mul
    (contDiff_const.sub (hi.pow 2))).mul
    (contDiff_const.sub ((BranchTrial.smooth_coordinates.2.2.comp hz).pow 2))

theorem smooth_beta (i : Fin 4) : ContDiffAt ℝ ω (fun w : ℂ => BranchTrial.betaSphere (root i + w ^ 2)) 0 := by
  have hu : ContDiffAt ℝ ω (unitFactor i) 0 :=
    (smooth_radicand i).contDiffAt.sqrt (by rw [radicand_zero]; norm_num)
  simpa only [← beta_factorization] using (smooth_radial i).contDiffAt.mul hu

/-- Every finite source invariant trial is analytic in the actual branch chart at root i. -/
theorem smooth_trial {J : Type*} (i : Fin 4) (s : Finset J) (coef : J → ℝ)
    (a b : J → ℕ) (c : J → Fin 2) :
    ContDiffAt ℝ ω (fun w => BranchChart.affineTrial s coef a b c (FiniteBranch.parametrization (root i) w)) 0 := by
  have hz : ContDiff ℝ ω (fun w : ℂ => root i + w ^ 2) := contDiff_const.add (contDiff_id.pow 2)
  have hx : ContDiff ℝ ω (fun w : ℂ => 3 * BranchTrial.sigma4 (root i + w ^ 2) - 2) :=
    (contDiff_const.mul (BranchTrial.smooth_invariants.1.comp hz)).sub contDiff_const
  have hy : ContDiff ℝ ω (fun w : ℂ => 54 * BranchTrial.sigma6 (root i + w ^ 2) - 1) :=
    (contDiff_const.mul (BranchTrial.smooth_invariants.2.comp hz)).sub contDiff_const
  apply ContDiffAt.sum
  intro j hj
  have hp : ContDiffAt ℝ ω (fun w : ℂ =>
      (3 * BranchTrial.sigma4 (root i + w ^ 2) - 2) ^ a j *
      (54 * BranchTrial.sigma6 (root i + w ^ 2) - 1) ^ b j *
      BranchTrial.betaSphere (root i + w ^ 2) ^ (c j : ℕ)) 0 :=
    ((hx.contDiffAt.pow (a j)).mul (hy.contDiffAt.pow (b j))).mul ((smooth_beta i).pow (c j : ℕ))
  exact contDiffAt_const.mul hp

/-- Nonzero analytic coefficient of the quadratic vanishing at each finite root. -/
def coefficient (i : Fin 4) (w : ℂ) : ℝ := unitFactor i w / (1 + normSq (root i + w ^ 2))

theorem quadratic_zero (i : Fin 4) (w : ℂ) :
    BranchTrial.betaSphere (root i + w ^ 2) = normSq w * coefficient i w := by
  rw [beta_factorization]
  unfold radial coefficient
  ring

theorem unitFactor_zero (i : Fin 4) : unitFactor i 0 = 2 := by
  rw [unitFactor, radicand_zero, show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

theorem coefficient_zero (i : Fin 4) : coefficient i 0 = 1 := by
  rw [coefficient, unitFactor_zero]
  fin_cases i <;> norm_num [root, normSq_apply]

theorem smooth_coefficient (i : Fin 4) : ContDiffAt ℝ ω (coefficient i) 0 := by
  have hz : ContDiff ℝ ω (fun w : ℂ => root i + w ^ 2) := contDiff_const.add (contDiff_id.pow 2)
  have hu : ContDiffAt ℝ ω (unitFactor i) 0 :=
    (smooth_radicand i).contDiffAt.sqrt (by rw [radicand_zero]; norm_num)
  exact hu.div (contDiffAt_const.add (BranchTrial.smooth_normSq.comp hz).contDiffAt)
    (ne_of_gt (by linarith [BranchTrial.normSq_nonneg (root i + (0 : ℂ) ^ 2)]))

theorem beta_first_derivative_zero (i : Fin 4) :
    HasFDerivAt (fun w : ℂ => BranchTrial.betaSphere (root i + w ^ 2)) (0 : ℂ →L[ℝ] ℝ) 0 := by
  have hc := ((smooth_coefficient i).differentiableAt (by simp)).hasFDerivAt
  have h := BranchTrial.normSq_first_derivative_zero.fun_mul hc
  simpa only [← quadratic_zero, map_zero, zero_smul, smul_zero, add_zero] using h

theorem beta_model : BranchTrial.betaSphere (root 0 + (1 / 2 : ℂ) ^ 2) = 360 / 1681 := by
  rw [beta_factorization]
  have hu : unitFactor 0 (1 / 2 : ℂ) = 90 / 41 := by
    unfold unitFactor radicand inactive root BranchTrial.sphereX BranchTrial.sphereY BranchTrial.sphereZ
    norm_num [normSq_apply, pow_two, mul_re, mul_im]
    rw [show (8100 : ℝ) = 90 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 90),
      show (1681 : ℝ) = 41 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 41)]
  rw [hu]
  norm_num [radial, root, normSq_apply, pow_two, mul_re, mul_im]

end Bolza.FiniteTrial
