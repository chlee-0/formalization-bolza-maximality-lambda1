/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CurveInversion
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section
namespace Bolza.BranchTrial
open Complex
open scoped ContDiff

/-- Stereographic sphere coordinates at the north branch value. -/
def sphereX (z : ℂ) : ℝ := 2 * z.re / (1 + normSq z)
def sphereY (z : ℂ) : ℝ := 2 * z.im / (1 + normSq z)
def sphereZ (z : ℂ) : ℝ := (1 - normSq z) / (1 + normSq z)

def betaSphere (z : ℂ) : ℝ := Real.sqrt ((1 - sphereX z ^ 2) * (1 - sphereY z ^ 2) * (1 - sphereZ z ^ 2))
def betaPullback (w : ℂ) : ℝ := betaSphere (w ^ 2)
def radial (w : ℂ) : ℝ := 2 * normSq w / (1 + normSq (w ^ 2))
def unitFactor (w : ℂ) : ℝ := Real.sqrt ((1 - sphereX (w ^ 2) ^ 2) * (1 - sphereY (w ^ 2) ^ 2))

theorem normSq_nonneg (z : ℂ) : 0 ≤ normSq z := by
  rw [normSq_apply]
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

theorem normSq_square (w : ℂ) : normSq (w ^ 2) = normSq w ^ 2 := by
  simp only [normSq_apply, pow_two, mul_re, mul_im]
  ring

theorem radial_square (w : ℂ) : 1 - sphereZ (w ^ 2) ^ 2 = radial w ^ 2 := by
  have h : 1 + normSq (w ^ 2) ≠ 0 := ne_of_gt (by linarith [normSq_nonneg (w ^ 2)])
  unfold sphereZ radial
  field_simp [h]
  simp only [normSq_square]
  ring

/-- The apparent square-root singularity becomes a quadratic zero under the
actual ramification model z=w². No surface chart is assumed by this identity. -/
theorem beta_factorization (w : ℂ) : betaPullback w = radial w * unitFactor w := by
  unfold betaPullback betaSphere
  rw [radial_square]
  have heq : (1 - sphereX (w ^ 2) ^ 2) * (1 - sphereY (w ^ 2) ^ 2) * radial w ^ 2 =
      radial w ^ 2 * ((1 - sphereX (w ^ 2) ^ 2) * (1 - sphereY (w ^ 2) ^ 2)) := by ring
  have hr : 0 ≤ radial w := div_nonneg (mul_nonneg (by norm_num) (normSq_nonneg w))
    (by linarith [normSq_nonneg (w ^ 2)])
  rw [heq, Real.sqrt_mul (sq_nonneg (radial w)), Real.sqrt_sq hr]
  rfl

theorem smooth_normSq : ContDiff ℝ ω (fun z : ℂ => normSq z) := by
  have hr : ContDiff ℝ ω (fun z : ℂ => z.re) := reCLM.contDiff
  have hi : ContDiff ℝ ω (fun z : ℂ => z.im) := imCLM.contDiff
  simpa only [normSq_apply, pow_two] using (hr.mul hr).add (hi.mul hi)

theorem smooth_coordinates : ContDiff ℝ ω sphereX ∧ ContDiff ℝ ω sphereY ∧ ContDiff ℝ ω sphereZ := by
  have hn : ∀ z : ℂ, 1 + normSq z ≠ 0 := fun z => ne_of_gt (by linarith [normSq_nonneg z])
  exact ⟨(contDiff_const.mul reCLM.contDiff).div (contDiff_const.add smooth_normSq) hn,
    (contDiff_const.mul imCLM.contDiff).div (contDiff_const.add smooth_normSq) hn,
    (contDiff_const.sub smooth_normSq).div (contDiff_const.add smooth_normSq) hn⟩

theorem smooth_radial : ContDiff ℝ ω radial := by
  have hw : ContDiff ℝ ω (fun w : ℂ => w ^ 2) := contDiff_id.pow 2
  exact (contDiff_const.mul smooth_normSq).div (contDiff_const.add (smooth_normSq.comp hw))
    (fun w => ne_of_gt (by linarith [normSq_nonneg (w ^ 2)]))

theorem unitFactor_zero : unitFactor 0 = 1 := by
  norm_num [unitFactor, sphereX, sphereY]

theorem smooth_unitFactor_at_zero : ContDiffAt ℝ ω unitFactor 0 := by
  have hw : ContDiff ℝ ω (fun w : ℂ => w ^ 2) := contDiff_id.pow 2
  have hX := smooth_coordinates.1.comp hw
  have hY := smooth_coordinates.2.1.comp hw
  exact (((contDiff_const.sub (hX.pow 2)).mul (contDiff_const.sub (hY.pow 2))).contDiffAt).sqrt
    (by norm_num [sphereX, sphereY])

theorem smooth_beta_at_zero : ContDiffAt ℝ ω betaPullback 0 := by
  have h := smooth_radial.contDiffAt.mul smooth_unitFactor_at_zero
  simpa only [← beta_factorization] using h

/-- The smooth, nonzero local coefficient of normSq(w). -/
def branchCoefficient (w : ℂ) : ℝ := 2 / (1 + normSq (w ^ 2)) * unitFactor w

theorem beta_quadratic (w : ℂ) : betaPullback w = normSq w * branchCoefficient w := by
  rw [beta_factorization]
  unfold radial branchCoefficient
  ring

theorem coefficient_zero : branchCoefficient 0 = 2 := by
  norm_num [branchCoefficient, unitFactor_zero]

theorem smooth_coefficient_at_zero : ContDiffAt ℝ ω branchCoefficient 0 := by
  have hw : ContDiff ℝ ω (fun w : ℂ => w ^ 2) := contDiff_id.pow 2
  have hden : ContDiff ℝ ω (fun w : ℂ => 1 + normSq (w ^ 2)) := contDiff_const.add (smooth_normSq.comp hw)
  exact (contDiffAt_const.div hden.contDiffAt (by norm_num)).mul smooth_unitFactor_at_zero

theorem normSq_first_derivative_zero : HasFDerivAt (fun w : ℂ => normSq w) (0 : ℂ →L[ℝ] ℝ) (0 : ℂ) := by
  have hr : HasFDerivAt (fun w : ℂ => w.re) reCLM 0 := reCLM.hasFDerivAt
  have hi : HasFDerivAt (fun w : ℂ => w.im) imCLM 0 := imCLM.hasFDerivAt
  simpa only [normSq_apply, zero_re, zero_im, zero_smul, add_zero] using (hr.fun_mul hr).fun_add (hi.fun_mul hi)

theorem beta_first_derivative_zero : HasFDerivAt betaPullback (0 : ℂ →L[ℝ] ℝ) (0 : ℂ) := by
  have hc := (smooth_coefficient_at_zero.differentiableAt (by simp)).hasFDerivAt
  have h := normSq_first_derivative_zero.fun_mul hc
  simpa only [← beta_quadratic, map_zero, zero_smul, smul_zero, add_zero] using h

theorem beta_zero : betaPullback 0 = 0 := by norm_num [betaPullback, betaSphere, sphereX, sphereY, sphereZ]

theorem beta_even (w : ℂ) : betaPullback (-w) = betaPullback w := by simp only [betaPullback, neg_sq]

def sigma4 (z : ℂ) : ℝ := sphereX z ^ 4 + sphereY z ^ 4 + sphereZ z ^ 4
def sigma6 (z : ℂ) : ℝ := sphereX z ^ 2 * sphereY z ^ 2 * sphereZ z ^ 2

theorem smooth_invariants : ContDiff ℝ ω sigma4 ∧ ContDiff ℝ ω sigma6 :=
  ⟨((smooth_coordinates.1.pow 4).add (smooth_coordinates.2.1.pow 4)).add (smooth_coordinates.2.2.pow 4),
    ((smooth_coordinates.1.pow 2).mul (smooth_coordinates.2.1.pow 2)).mul (smooth_coordinates.2.2.pow 2)⟩

/-- The source basis x^a y^b beta^c, with x=3 sigma4-2, y=54 sigma6-1,
c=0 or 1, evaluated in the branch uniformizer. -/
def basis (a b : ℕ) (c : Fin 2) (w : ℂ) : ℝ :=
  (3 * sigma4 (w ^ 2) - 2) ^ a * (54 * sigma6 (w ^ 2) - 1) ^ b * betaPullback w ^ (c : ℕ)

theorem smooth_basis_at_zero (a b : ℕ) (c : Fin 2) : ContDiffAt ℝ ω (basis a b c) 0 := by
  have hw : ContDiff ℝ ω (fun w : ℂ => w ^ 2) := contDiff_id.pow 2
  have hx : ContDiff ℝ ω (fun w : ℂ => 3 * sigma4 (w ^ 2) - 2) :=
    (contDiff_const.mul (smooth_invariants.1.comp hw)).sub contDiff_const
  have hy : ContDiff ℝ ω (fun w : ℂ => 54 * sigma6 (w ^ 2) - 1) :=
    (contDiff_const.mul (smooth_invariants.2.comp hw)).sub contDiff_const
  exact ((hx.contDiffAt.pow a).mul (hy.contDiffAt.pow b)).mul (smooth_beta_at_zero.pow (c : ℕ))

def trial {I : Type*} (s : Finset I) (coef : I → ℝ) (a b : I → ℕ) (c : I → Fin 2) (w : ℂ) : ℝ :=
  ∑ i ∈ s, coef i * basis (a i) (b i) (c i) w

theorem smooth_trial_at_zero {I : Type*} (s : Finset I) (coef : I → ℝ) (a b : I → ℕ) (c : I → Fin 2) :
    ContDiffAt ℝ ω (trial s coef a b c) 0 := by
  exact ContDiffAt.sum (fun i _ => contDiffAt_const.mul (smooth_basis_at_zero (a i) (b i) (c i)))

/-- Nonzero point: z=1/4, X=8/17, Y=0, Z=15/17. -/
theorem beta_half : betaPullback (1 / 2 : ℂ) = 120 / 289 := by
  rw [beta_factorization]
  have hunit : unitFactor (1 / 2 : ℂ) = 15 / 17 := by
    unfold unitFactor sphereX sphereY
    norm_num [normSq_apply, pow_two, mul_re, mul_im]
    rw [show (225 : ℝ) = 15 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 15),
      show (289 : ℝ) = 17 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17)]
  rw [hunit]
  norm_num [radial, normSq_apply, pow_two, mul_re, mul_im]

/-- A non-real uniformizer tests the complex norm-square and squaring map. -/
theorem beta_complex : betaPullback ((1 + I) / 2) = 12 / 25 := by
  rw [beta_factorization]
  have hunit : unitFactor ((1 + I) / 2) = 3 / 5 := by
    unfold unitFactor sphereX sphereY
    norm_num [normSq_apply, pow_two, mul_re, mul_im]
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3),
      show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
  rw [hunit]
  norm_num [radial, normSq_apply, pow_two, mul_re, mul_im]

theorem affine_trial_model :
    trial Finset.univ (fun _ : Fin 2 => 1) (fun _ => 0) (fun _ => 0) (fun i => i) (1 / 2 : ℂ) = 409 / 289 ∧
    ContDiffAt ℝ ω (trial Finset.univ (fun _ : Fin 2 => 1) (fun _ => 0) (fun _ => 0) (fun i => i)) 0 := by
  constructor
  · norm_num [trial, Fin.sum_univ_two, basis, beta_half]
  · exact smooth_trial_at_zero _ _ _ _ _

end Bolza.BranchTrial
