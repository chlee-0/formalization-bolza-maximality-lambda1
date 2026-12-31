/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.EllipticOrbitalPrimitive

open MeasureTheory Set

def primitive (a v : ℝ) : ℝ := 2 * Real.arctan (Real.sqrt (v / a))

def derivative (a v : ℝ) : ℝ := Real.sqrt a / Real.sqrt v / (v + a)

theorem primitive_continuous (a : ℝ) : Continuous (primitive a) := by
  unfold primitive
  exact continuous_const.mul
    (Real.continuous_arctan.comp (Real.continuous_sqrt.comp (continuous_id.div_const a)))

theorem primitive_derivative {a v : ℝ} (ha : 0 < a) (hv : 0 < v) :
    HasDerivAt (primitive a) (derivative a v) v := by
  have h := ((Real.hasDerivAt_arctan _).comp v
    ((Real.hasDerivAt_sqrt (div_pos hv ha).ne').comp v ((hasDerivAt_id v).div_const a))).const_mul 2
  refine h.congr_deriv ?_
  simp only [id_eq, Function.comp_apply, derivative]
  rw [Real.sq_sqrt (div_nonneg hv.le ha.le), Real.sqrt_div hv.le]
  field_simp [ha.ne', (Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hv).ne',
    (add_pos hv ha).ne', (show 1 + v / a ≠ 0 by positivity)]
  <;> ring

def slice (a v w : ℝ) : ℝ := 1 / (Real.sqrt (v - w) * Real.sqrt (w + a))

private def chart (a v t : ℝ) : ℝ := (v - a * t ^ 2) / (1 + t ^ 2)

private def jac (a v t : ℝ) : ℝ := -(2 * (v + a) * t) / (1 + t ^ 2) ^ 2

private theorem chart_derivative (a v t : ℝ) : HasDerivAt (chart a v) (jac a v t) t := by
  have h : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  refine (((h.const_mul a).const_sub v).div (h.const_add 1)
    (by positivity : 1 + t ^ 2 ≠ 0)).congr_deriv ?_
  unfold jac
  field_simp [show 1 + t ^ 2 ≠ 0 by positivity] <;> ring

private theorem chart_image {a v : ℝ} (ha : 0 < a) (hv : 0 < v) :
    chart a v '' Ioo 0 (Real.sqrt (v / a)) = Ioo 0 v := by
  have hroot := Real.sq_sqrt (div_nonneg hv.le ha.le)
  ext w
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht' := (sq_lt_sq₀ ht.1.le (Real.sqrt_nonneg _)).2 ht.2
    rw [hroot, lt_div_iff₀ ha] at ht'
    constructor
    · exact div_pos (by linarith [ht'] : 0 < v - a * t ^ 2) (by positivity)
    · apply (div_lt_iff₀ (by positivity : 0 < 1 + t ^ 2)).2
      nlinarith [mul_pos (add_pos hv ha) (sq_pos_of_pos ht.1)]
  · intro hw
    let t := Real.sqrt ((v - w) / (w + a))
    have hw₀ : 0 < w := hw.1
    have hwv : w < v := hw.2
    have hwa : 0 < w + a := add_pos hw₀ ha
    have ht : t ^ 2 = (v - w) / (w + a) :=
      Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hwv.le) hwa.le)
    refine ⟨t, ⟨Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hwv) hwa), ?_⟩, ?_⟩
    · apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).1
      rw [ht, hroot, div_lt_div_iff₀ hwa ha]
      nlinarith [mul_pos hw₀ (add_pos hv ha)]
    · unfold chart
      apply (div_eq_iff (by positivity : 1 + t ^ 2 ≠ 0)).2
      rw [ht]
      field_simp [hwa.ne'] <;> ring

private theorem chart_inj {a v b : ℝ} (ha : 0 < a) (hv : 0 < v) :
    InjOn (chart a v) (Ioo 0 b) := by
  intro x hx y hy he
  change (v - a * x ^ 2) / (1 + x ^ 2) = (v - a * y ^ 2) / (1 + y ^ 2) at he
  have h := (div_eq_div_iff (by positivity : 1 + x ^ 2 ≠ 0)
    (by positivity : 1 + y ^ 2 ≠ 0)).mp he
  have he' : (v + a) * (y ^ 2 - x ^ 2) = 0 := by linear_combination h
  have hsq := sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_left (add_pos hv ha).ne')
  exact ((sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right (by linarith [hx.1, hy.1])).symm

private theorem chart_weight {a v t : ℝ} (ha : 0 < a) (hv : 0 < v) (ht : 0 < t) :
    |jac a v t| • slice a v (chart a v t) = 2 / (1 + t ^ 2) := by
  have h : 0 < (v + a) / (1 + t ^ 2) := by positivity
  have h₁ : v - chart a v t = ((v + a) / (1 + t ^ 2)) * t ^ 2 := by
    unfold chart
    field_simp <;> ring
  have h₂ : chart a v t + a = (v + a) / (1 + t ^ 2) := by
    unfold chart
    field_simp <;> ring
  have h₃ : Real.sqrt (v - chart a v t) * Real.sqrt (chart a v t + a) =
      ((v + a) / (1 + t ^ 2)) * t := by
    rw [h₁, h₂, Real.sqrt_mul h.le, Real.sqrt_sq ht.le]
    calc
      _ = (Real.sqrt ((v + a) / (1 + t ^ 2))) ^ 2 * t := by ring
      _ = _ := by rw [Real.sq_sqrt h.le]
  rw [smul_eq_mul, slice, h₃, jac, abs_div, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ 2 * (v + a) * t),
    abs_of_nonneg (sq_nonneg (1 + t ^ 2))]
  field_simp [ht.ne', (add_pos hv ha).ne', (show 1 + t ^ 2 ≠ 0 by positivity)] <;> ring

private theorem continuous_slice_density : Continuous (fun t : ℝ => 2 / (1 + t ^ 2)) := by
  have hc : Continuous (fun t : ℝ => 1 + t ^ 2) := continuous_const.add (continuous_id.pow 2)
  exact continuous_const.div hc (fun t => (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t)).ne')

theorem slice_integrable {a v : ℝ} (ha : 0 < a) (hv : 0 < v) :
    IntegrableOn (slice a v) (Ioo 0 v) := by
  rw [← chart_image ha hv]
  apply (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun x _ => (chart_derivative a v x).hasDerivWithinAt) (chart_inj ha hv) _).2
  exact (continuous_slice_density.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
    (fun _ ht => (chart_weight ha hv ht.1).symm) measurableSet_Ioo

theorem slice_integral {a v : ℝ} (ha : 0 < a) (hv : 0 < v) :
    (∫ w in Ioo 0 v, slice a v w) = primitive a v := by
  let b := Real.sqrt (v / a)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  calc
    _ = ∫ t in Ioo 0 b, |jac a v t| • slice a v (chart a v t) := by
      rw [← chart_image ha hv]
      exact integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun x _ => (chart_derivative a v x).hasDerivWithinAt) (chart_inj ha hv) _
    _ = ∫ t in Ioo 0 b, 2 / (1 + t ^ 2) :=
      setIntegral_congr_fun measurableSet_Ioo fun _ ht => chart_weight ha hv ht.1
    _ = primitive a v := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb]
      have h (t : ℝ) : HasDerivAt (fun x => 2 * Real.arctan x) (2 / (1 + t ^ 2)) t := by
        simpa only [mul_one_div] using (Real.hasDerivAt_arctan t).const_mul 2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
        (continuous_slice_density.intervalIntegrable _ _)]
      simp [primitive, b]

end Bolza.SpectralTrace.EllipticOrbitalPrimitive
