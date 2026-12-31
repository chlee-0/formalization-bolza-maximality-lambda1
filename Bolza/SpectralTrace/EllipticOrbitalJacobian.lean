/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.EllipticOrbitalJacobian

open MeasureTheory Set

def radialArg (a t : ℝ) : ℝ := 4 * a * t ^ 2 / (1 - t ^ 2) ^ 2

theorem disk_radius (r : ℝ) :
    Real.sinh r = 2 * Real.tanh (r / 2) / (1 - Real.tanh (r / 2) ^ 2) := by
  have hc := Real.cosh_sq_sub_sinh_sq (r / 2)
  have hd : Real.cosh (r / 2) ≠ 0 := (Real.cosh_pos _).ne'
  rw [Real.tanh_eq_sinh_div_cosh, div_pow,
    show 1 - Real.sinh (r / 2) ^ 2 / Real.cosh (r / 2) ^ 2 = 1 / Real.cosh (r / 2) ^ 2 by
      apply (eq_div_iff (pow_ne_zero 2 hd)).2
      rw [sub_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hd)]
      exact hc]
  conv_lhs => rw [show r = 2 * (r / 2) by ring, Real.sinh_two_mul]
  field_simp [hd] <;> ring

theorem radialArg_tanh (a r : ℝ) :
    radialArg a (Real.tanh (r / 2)) = a * Real.sinh r ^ 2 := by
  rw [disk_radius r, radialArg, div_pow]
  simp only [div_eq_mul_inv]
  ring

private theorem den_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < 1 - t ^ 2 := by
  nlinarith [ht.1, ht.2, mul_pos ht.1 (sub_pos.mpr ht.2)]

private def jac (a t : ℝ) : ℝ := 8 * a * t * (1 + t ^ 2) / (1 - t ^ 2) ^ 3

private theorem radial_derivative (a : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (radialArg a) (jac a t) t := by
  have h : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hd := den_pos ht
  refine ((h.const_mul (4 * a)).div ((h.const_sub 1).pow 2)
    (pow_ne_zero 2 hd.ne')).congr_deriv ?_
  simp only [jac, Pi.pow_apply, Nat.cast_ofNat, show 2 - 1 = 1 by norm_num, pow_one]
  field_simp [hd.ne'] <;> ring

private theorem radial_image {a : ℝ} (ha : 0 < a) : radialArg a '' Ioo 0 1 = Ioi 0 := by
  ext w
  constructor
  · rintro ⟨t, ht, rfl⟩
    change 0 < radialArg a t
    unfold radialArg
    exact div_pos (mul_pos (mul_pos (by norm_num) ha) (sq_pos_of_pos ht.1))
      (sq_pos_of_pos (den_pos ht))
  · intro hw
    have hr : 0 < Real.sqrt (w / a) := Real.sqrt_pos.mpr (div_pos hw ha)
    let r := Real.arsinh (Real.sqrt (w / a))
    have hr₀ : 0 < r := by
      rw [← Real.sinh_pos_iff, Real.sinh_arsinh]
      exact hr
    refine ⟨Real.tanh (r / 2), ⟨?_, Real.tanh_lt_one _⟩, ?_⟩
    · rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr (half_pos hr₀)) (Real.cosh_pos _)
    · rw [radialArg_tanh, Real.sinh_arsinh, Real.sq_sqrt (div_nonneg hw.le ha.le)]
      field_simp

private theorem radial_inj {a : ℝ} (ha : 0 < a) : InjOn (radialArg a) (Ioo 0 1) := by
  apply StrictMonoOn.injOn
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun t ht => (radial_derivative a ht).continuousAt.continuousWithinAt) ?_
  intro t ht
  have ht' := interior_subset ht
  have hp := ht'.1
  rw [(radial_derivative a ht').deriv, jac]
  exact div_pos (by positivity) (pow_pos (den_pos ht') _)

private theorem radial_weight {a t : ℝ} (ha : 0 < a) (ht : t ∈ Ioo (0 : ℝ) 1) :
    Real.pi / Real.sqrt a * (|jac a t| / Real.sqrt (radialArg a t + a)) =
      t * (4 / (1 - t ^ 2) ^ 2) * (2 * Real.pi) := by
  have hd := den_pos ht
  have hp := ht.1
  have hnum : radialArg a t + a = a * ((1 + t ^ 2) / (1 - t ^ 2)) ^ 2 := by
    unfold radialArg
    field_simp [hd.ne'] <;> ring
  rw [hnum, Real.sqrt_mul ha.le, Real.sqrt_sq (div_nonneg (by positivity) hd.le),
    jac, abs_of_pos (by positivity : 0 < 8 * a * t * (1 + t ^ 2) / (1 - t ^ 2) ^ 3)]
  have hs : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
  calc
    _ = (Real.pi * (8 * a * t * (1 + t ^ 2))) /
        ((1 - t ^ 2) ^ 3 * (Real.sqrt a * Real.sqrt a) *
          ((1 + t ^ 2) / (1 - t ^ 2))) := by
      field_simp [hd.ne', (Real.sqrt_pos.mpr ha).ne',
        (show 1 + t ^ 2 ≠ 0 by positivity)] <;> ring
    _ = _ := by
      rw [hs]
      field_simp [hd.ne', ha.ne', (show 1 + t ^ 2 ≠ 0 by positivity)] <;> ring

theorem radial_substitute {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) :
    (∫ t in Ioo (0 : ℝ) 1, t * (4 / (1 - t ^ 2) ^ 2) * (2 * Real.pi) * f (radialArg a t)) =
      (Real.pi / Real.sqrt a) * (∫ w in Ioi (0 : ℝ), f w / Real.sqrt (w + a)) := by
  conv_rhs => rw [← radial_image ha, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun x hx => (radial_derivative a hx).hasDerivWithinAt) (radial_inj ha), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  rw [smul_eq_mul, ← radial_weight ha ht]
  simp only [div_eq_mul_inv]
  ring

end Bolza.SpectralTrace.EllipticOrbitalJacobian
