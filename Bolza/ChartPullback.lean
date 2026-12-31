/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CurveInversion
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section
noncomputable section
namespace Bolza.ChartPullback
open Complex
open scoped ComplexConjugate

theorem inversion_derivative (z : ℂ) (hz : z ≠ 0) :
    HasDerivAt (fun w : ℂ => 1 / w) (-1 / z ^ 2) z := by
  simpa only [neg_div, one_div] using (hasDerivAt_inv hz)

theorem negation_derivative (z : ℂ) : HasDerivAt (fun w : ℂ => -w) (-1) z :=
  (hasDerivAt_id z).neg

theorem cycle_derivative (z : ℂ) (hz : z + I ≠ 0) :
    HasDerivAt Bolza.CurveInversion.mobiusCycle (-2 * I / (z + I) ^ 2) z := by
  have h := (((hasDerivAt_id z).sub_const I).neg).div
    ((hasDerivAt_id z).add_const I) hz
  convert h using 1
  · rfl
  · change -2 * I / (z + I) ^ 2 =
      (-1 * (z + I) - (-(z - I)) * 1) / (z + I) ^ 2
    ring

theorem inversion_jacobian_sq (z : ℂ) (hz : z ≠ 0) :
    (-1 / z ^ 2) ^ 2 = 1 / z ^ 4 := by field_simp

theorem cycle_jacobian_sq (z : ℂ) :
    (-2 * I / (z + I) ^ 2) ^ 2 = -4 / (z + I) ^ 4 := by
  rw [div_pow, mul_pow, I_sq]
  ring

theorem v_inversion_deriv (k : Fin 3) (z : ℂ) (hz : z ≠ 0) (hp : z ^ 5 - z ≠ 0) :
    CurveInversion.v k (1 / z) * (deriv (fun w : ℂ => 1 / w) z) ^ 2 =
      (Octahedral.charX k : ℂ) * CurveInversion.v k z := by
  rw [(inversion_derivative z hz).deriv, inversion_jacobian_sq z hz]
  simpa only [div_eq_mul_inv, one_mul] using CurveInversion.v_inversion k z hz hp

theorem v_negation_deriv (k : Fin 3) (z : ℂ) (hp : z ^ 5 - z ≠ 0) :
    CurveInversion.v k (-z) * (deriv (fun w : ℂ => -w) z) ^ 2 =
      (Octahedral.charZ k : ℂ) * CurveInversion.v k z := by
  rw [(negation_derivative z).deriv]
  norm_num
  exact CurveInversion.v_negation k z hp

theorem v_cycle_deriv (k : Fin 3) (z : ℂ) (hp : z ^ 5 - z ≠ 0) :
    CurveInversion.v k (CurveInversion.mobiusCycle z) *
      (deriv CurveInversion.mobiusCycle z) ^ 2 =
      ![-CurveInversion.v 2 z, CurveInversion.v 0 z, -CurveInversion.v 1 z] k := by
  rw [(cycle_derivative z (CurveInversion.cycle_denominator_nonzero z hp)).deriv,
    cycle_jacobian_sq]
  exact CurveInversion.v_cycle k z hp

/-- The metric convention is rho |dz|², so a harmonic coefficient is conj(q)/rho. -/
def beltrami (q : ℂ) (rho : ℝ) : ℂ := conj q / (rho : ℂ)

theorem beltrami_pullback (q J : ℂ) (rho : ℝ) (hJ : J ≠ 0) (hrho : rho ≠ 0) :
    beltrami (q * J ^ 2) (rho * normSq J) = beltrami q rho * (conj J / J) := by
  have hconj : conj J ≠ 0 := by simpa using hJ
  have hr : (rho : ℂ) ≠ 0 := by exact_mod_cast hrho
  simp only [beltrami, map_mul, map_pow, Complex.ofReal_mul]
  rw [normSq_eq_conj_mul_self]
  field_simp [hJ, hconj, hr]
  <;> ring

/-- The coefficient character passes to the harmonic Beltrami coefficient once
the actual metric density has its isometry transformation. -/
theorem beltrami_character (q1 q0 J : ℂ) (rho1 rho0 eps : ℝ)
    (hJ : J ≠ 0) (hrho : rho1 ≠ 0) (hq : q1 * J ^ 2 = eps • q0)
    (hmetric : rho1 * normSq J = rho0) :
    beltrami q1 rho1 * (conj J / J) = eps • beltrami q0 rho0 := by
  rw [← beltrami_pullback q1 J rho1 hJ hrho, hmetric, hq]
  simp [beltrami, Complex.real_smul, map_mul]
  <;> ring

/-- The stated first-variation coefficient acquires the area Jacobian normSq(J). -/
theorem variation_density (mu a b J : ℂ) (hJ : J ≠ 0) :
    -8 * (mu * (conj J / J) * (a * J) * (b * J)).re =
      normSq J * (-8 * (mu * a * b).re) := by
  have he : mu * (conj J / J) * (a * J) * (b * J) =
      (mu * a * b) * (normSq J : ℂ) := by
    rw [normSq_eq_conj_mul_self]
    field_simp [hJ]
    <;> ring
  rw [he]
  simp [Complex.mul_re]
  <;> ring

end Bolza.ChartPullback
