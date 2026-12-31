/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.ConvolutionLineTest
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Convolution with the normalized box and identification of the half-test. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.ConvolutionLineTestBox

open MeasureTheory Set
open scoped Convolution ContDiff
open ConvolutionLineTest (halfTest)
open SigmaCapClassesProfile (halfHeight halfRadius)
open AbelTriangularHalfTest (triangular)

abbrev d : ℝ := 3 / 10
abbrev M := ContinuousLinearMap.mul ℝ ℝ

def box : ℝ → ℝ := (Icc (-d) d).indicator fun _ => (2 * d)⁻¹

theorem box_measurable : Measurable box :=
  measurable_const.indicator measurableSet_Icc

theorem box_nonneg (t : ℝ) : 0 ≤ box t := by
  unfold box
  by_cases ht : t ∈ Icc (-d) d
  · rw [indicator_of_mem ht] <;> norm_num
  · rw [indicator_of_notMem ht] <;> norm_num

theorem box_bound (t : ℝ) : ‖box t‖ ≤ (2 * d)⁻¹ := by
  rw [Real.norm_of_nonneg (box_nonneg t)]
  unfold box
  by_cases ht : t ∈ Icc (-d) d
  · rw [indicator_of_mem ht] <;> norm_num
  · rw [indicator_of_notMem ht] <;> norm_num

theorem box_integrable : Integrable box := by
  apply (integrable_indicator_iff measurableSet_Icc).2
  exact integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)

theorem integral_box : ∫ t : ℝ, box t = 1 := by
  rw [box, integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by norm_num)]
  norm_num [smul_eq_mul]

private theorem box_mem (s t : ℝ) : s - t ∈ Icc (-d) d ↔ t ∈ Icc (s-d) (s+d) := by
  simp only [mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem convolve_box (f : ℝ → ℝ) (s : ℝ) :
    (f ⋆[M, volume] box) s = (2*d)⁻¹ * ∫ t in (s-d)..(s+d), f t := by
  have hp (t : ℝ) : f t * box (s - t) =
      (Icc (s-d) (s+d)).indicator (fun u => (2*d)⁻¹ * f u) t := by
    unfold box
    by_cases h : t ∈ Icc (s-d) (s+d)
    · rw [indicator_of_mem ((box_mem s t).2 h), indicator_of_mem h, mul_comm]
    · rw [indicator_of_notMem (fun ht => h ((box_mem s t).1 ht)),
        indicator_of_notMem h, mul_zero]
  change (∫ t, f t * box (s - t)) = _
  simp_rw [hp]
  have hd : 0 ≤ d := by norm_num [d]
  have hs : s-d ≤ s+d := by linarith only [hd]
  rw [integral_indicator measurableSet_Icc, integral_const_mul, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hs]

private theorem box_sq_integrand (s t : ℝ) :
    box t * box (s-t) =
      (Icc (max (-d) (s-d)) (min d (s+d))).indicator (fun _ => ((2*d)⁻¹)^2) t := by
  have hmem : t ∈ Icc (max (-d) (s-d)) (min d (s+d)) ↔
      t ∈ Icc (-d) d ∧ s - t ∈ Icc (-d) d := by
    rw [box_mem]
    simp only [mem_Icc, max_le_iff, le_min_iff]
    tauto
  by_cases h₁ : t ∈ Icc (-d) d <;> by_cases h₂ : s-t ∈ Icc (-d) d
  · rw [box, indicator_of_mem h₁, indicator_of_mem h₂,
      indicator_of_mem (hmem.2 ⟨h₁, h₂⟩), pow_two]
  · rw [box, indicator_of_mem h₁, indicator_of_notMem h₂, mul_zero,
      indicator_of_notMem (fun h => h₂ (hmem.1 h).2)]
  · rw [box, indicator_of_notMem h₁, zero_mul,
      indicator_of_notMem (fun h => h₁ (hmem.1 h).1)]
  · rw [box, indicator_of_notMem h₁, zero_mul,
      indicator_of_notMem (fun h => h₁ (hmem.1 h).1)]

theorem box_sq : box ⋆[M, volume] box = halfTest := by
  funext s
  change (∫ t, box t * box (s-t)) = halfTest s
  simp_rw [box_sq_integrand]
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc]
  have hlen : min d (s+d) - max (-d) (s-d) = 2*d - |s| := by
    by_cases h : 0 ≤ s
    · rw [min_eq_left (by linarith : d ≤ s+d), max_eq_right (by linarith : -d ≤ s-d),
        abs_of_nonneg h]
      ring
    · have h' := le_of_not_ge h
      rw [min_eq_right (by linarith : s+d ≤ d), max_eq_left (by linarith : s-d ≤ -d),
        abs_of_nonpos h']
      ring
  rw [hlen]
  unfold halfTest triangular
  norm_num [smul_eq_mul, max_comm, mul_comm]

private theorem primitive_hasDerivAt {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) :
    HasDerivAt (fun u => ∫ t in 0..u, f t) (f s) s :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private theorem box_hasDerivAt {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) :
    HasDerivAt (f ⋆[M, volume] box) ((2*d)⁻¹ * (f (s+d) - f (s-d))) s := by
  have h₁ : HasDerivAt (fun u : ℝ => ∫ t in 0..(u+d), f t) (f (s+d)) s := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (primitive_hasDerivAt hf (s+d)).comp s ((hasDerivAt_id s).add_const d)
  have h₂ : HasDerivAt (fun u : ℝ => ∫ t in 0..(u-d), f t) (f (s-d)) s := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (primitive_hasDerivAt hf (s-d)).comp s ((hasDerivAt_id s).sub_const d)
  have he : (f ⋆[M, volume] box) =
      fun u => (2*d)⁻¹ * ((∫ t in 0..(u+d), f t) - ∫ t in 0..(u-d), f t) := by
    funext u
    rw [convolve_box]
    have h := intervalIntegral.integral_add_adjacent_intervals (μ := (volume : Measure ℝ))
      (hf.intervalIntegrable 0 (u-d)) (hf.intervalIntegrable (u-d) (u+d))
    apply congrArg (((2*d)⁻¹) * ·)
    linarith only [h]
  rw [he]
  exact (h₁.fun_sub h₂).const_mul ((2*d)⁻¹)

theorem contDiff_convolve_box {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ ((n : ℕ∞ω)+1) (f ⋆[M, volume] box) := by
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun s => (box_hasDerivAt hf.continuous s).differentiableAt, by simp, ?_⟩
  have he : deriv (f ⋆[M, volume] box) = fun s => (2*d)⁻¹ * (f (s+d) - f (s-d)) :=
    funext fun s => (box_hasDerivAt hf.continuous s).deriv
  rw [he]
  exact contDiff_const.mul ((hf.comp (contDiff_id.add contDiff_const)).sub
    (hf.comp (contDiff_id.sub contDiff_const)))

end Bolza.SpectralTrace.ConvolutionLineTestBox
