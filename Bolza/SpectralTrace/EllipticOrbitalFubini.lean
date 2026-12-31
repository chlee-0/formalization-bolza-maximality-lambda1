/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EllipticOrbitalPrimitive
import Bolza.SpectralTrace.AbelInversionBasic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.EllipticOrbitalFubini

open MeasureTheory Set
open AbelInversionBasic EllipticOrbitalPrimitive

theorem integrable_compact_halfline {f : ℝ → ℝ} {b : ℝ}
    (hf : ContinuousOn f (Ici 0)) (hs : ∀ x, b < x → f x = 0) :
    IntegrableOn f (Ioi 0) := by
  have h : IntegrableOn f (Icc 0 b) (volume : Measure ℝ) :=
    (hf.mono (show Icc 0 b ⊆ Ici 0 from fun _ hx => hx.1)).integrableOn_Icc
  refine ((integrable_indicator_iff measurableSet_Icc).mpr h).integrableOn.congr_fun
    (fun x hx => ?_) measurableSet_Ioi
  by_cases hxb : x ≤ b
  · exact indicator_of_mem (show x ∈ Icc 0 b from ⟨(mem_Ioi.mp hx).le, hxb⟩) _
  · rw [indicator_of_notMem (show x ∉ Icc 0 b from fun h => hxb h.2),
      hs x (lt_of_not_ge hxb)]

private def pair (a : ℝ) (q : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 < p.2 then q (max p.2 0) * slice a p.2 p.1 else 0

private theorem pair_measurable {a : ℝ} {q : ℝ → ℝ} (hq : ContinuousOn q (Ici 0)) :
    Measurable (pair a q) := by
  have hm : Continuous (fun p : ℝ × ℝ => q (max p.2 0)) :=
    hq.comp_continuous (continuous_snd.max continuous_const) (fun p => le_max_right p.2 0)
  have hk : Measurable (fun p : ℝ × ℝ => slice a p.2 p.1) := by
    unfold slice
    exact measurable_const.div
      ((Real.continuous_sqrt.measurable.comp (measurable_snd.sub measurable_fst)).mul
        (Real.continuous_sqrt.measurable.comp (measurable_fst.add measurable_const)))
  unfold pair
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
    (hm.measurable.mul hk) measurable_const

private theorem pair_right_ae (a : ℝ) (q : ℝ → ℝ) {v : ℝ} (hv : 0 < v) :
    (fun w => pair a q (w, v)) =ᵐ[volume.restrict (Ioi 0)]
      (Iio v).indicator (fun w => q v * slice a v w) := by
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with w hw
  by_cases h : w < v <;> simp [pair, max_eq_left hv.le, indicator_apply, mem_Iio, h]

private theorem pair_slice_integrable {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (q : ℝ → ℝ) :
    Integrable (fun w => pair a q (w, v)) (volume.restrict (Ioi 0)) := by
  refine ((integrable_indicator_iff measurableSet_Iio).mpr ?_).congr (pair_right_ae a q hv).symm
  rw [IntegrableOn, Measure.restrict_restrict measurableSet_Iio, inter_comm]
  exact (slice_integrable ha hv).const_mul _

private theorem pair_norm_slice {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (q : ℝ → ℝ) :
    (∫ w in Ioi (0 : ℝ), ‖pair a q (w, v)‖) = |q v| * primitive a v := by
  have hn : (fun w => ‖pair a q (w, v)‖) =ᵐ[volume.restrict (Ioi 0)]
      (Iio v).indicator (fun w => ‖q v * slice a v w‖) := by
    filter_upwards [pair_right_ae a q hv] with w hw
    exact (congrArg (norm : ℝ → ℝ) hw).trans
      (norm_indicator_eq_indicator_norm (fun t => q v * slice a v t) w)
  rw [integral_congr_ae hn, integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, inter_comm]
  change (∫ w in Ioo 0 v, ‖q v * slice a v w‖) = _
  rw [← slice_integral ha hv, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun w hw => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by unfold slice; positivity)]

private theorem pair_integrable {a b : ℝ} {q : ℝ → ℝ} (ha : 0 < a)
    (hq : ContinuousOn q (Ici 0)) (hs : ∀ v, b < v → q v = 0) :
    Integrable (pair a q) ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  apply (integrable_prod_iff' (pair_measurable (a := a) hq).aestronglyMeasurable).mpr
  constructor
  · exact (ae_restrict_mem measurableSet_Ioi).mono fun v hv => pair_slice_integrable ha hv q
  · refine (integrable_compact_halfline (hq.abs.mul (primitive_continuous a).continuousOn)
      (fun v hv => by
        change |q v| * primitive a v = 0
        rw [hs v hv, abs_zero, zero_mul])).congr ?_
    exact (ae_restrict_mem measurableSet_Ioi).mono fun v hv => (pair_norm_slice ha hv q).symm

private theorem pair_left_integral (a : ℝ) (q : ℝ → ℝ) {w : ℝ} (hw : 0 < w) :
    (∫ v in Ioi (0 : ℝ), pair a q (w, v)) = abel q w / Real.sqrt (w + a) := by
  have he : (fun v => pair a q (w, v)) =ᵐ[volume.restrict (Ioi 0)]
      (Ioi w).indicator (fun v => (q v / Real.sqrt (v - w)) / Real.sqrt (w + a)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    by_cases h : w < v
    · simp only [pair, max_eq_left (mem_Ioi.mp hv).le, slice, h, if_true,
        indicator_of_mem (mem_Ioi.mpr h)]
      rw [mul_one_div, ← div_div]
    · simp [pair, indicator_apply, mem_Ioi, h]
  rw [integral_congr_ae he, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hw.le), abel, integral_div]

private theorem pair_right_integral {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (q : ℝ → ℝ) :
    (∫ w in Ioi (0 : ℝ), pair a q (w, v)) = q v * primitive a v := by
  rw [integral_congr_ae (pair_right_ae a q hv), integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, inter_comm]
  change (∫ w in Ioo 0 v, q v * slice a v w) = _
  rw [integral_const_mul, slice_integral ha hv]

/-- Fubini on the triangular region, with absolute integrability on the product measure. -/
theorem swap_abel {a b : ℝ} {q : ℝ → ℝ} (ha : 0 < a)
    (hq : ContinuousOn q (Ici 0)) (hs : ∀ v, b < v → q v = 0) :
    (∫ w in Ioi (0 : ℝ), abel q w / Real.sqrt (w + a)) =
      ∫ v in Ioi (0 : ℝ), q v * primitive a v := by
  calc
    _ = ∫ w in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), pair a q (w, v) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ hw => (pair_left_integral a q hw).symm
    _ = ∫ v in Ioi (0 : ℝ), ∫ w in Ioi (0 : ℝ), pair a q (w, v) :=
      ((integral_prod _ (pair_integrable ha hq hs)).symm.trans
        (integral_prod_symm _ (pair_integrable ha hq hs)))
    _ = _ := setIntegral_congr_fun measurableSet_Ioi fun _ hv => pair_right_integral ha hv q

end Bolza.SpectralTrace.EllipticOrbitalFubini
