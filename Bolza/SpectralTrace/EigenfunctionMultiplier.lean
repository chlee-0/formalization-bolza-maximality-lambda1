/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.AbelHalfTestModelMultiplier
import Bolza.SpectralTrace.EigenfunctionMultiplierEquation
import Bolza.SpectralTrace.EigenfunctionMultiplierIntegral
import Bolza.SpectralTrace.EigenfunctionMultiplierUniqueness
import Bolza.SpectralTrace.SphericalTransformEigenfunction
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace Bolza.SpectralTrace.EigenfunctionMultiplier

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped UpperHalfPlane
open AbelDistanceSupport (distanceProfile)
open AbelTriangularHalfTest (triangular)
open SphericalTransformData (modelPower phase)
open EigenfunctionMultiplierDisk EigenfunctionMultiplierAverage EigenfunctionMultiplierEquation
open EigenfunctionMultiplierOrigin EigenfunctionMultiplierUniqueness EigenfunctionMultiplierIntegral

theorem modelPower_contDiffOn (r : ℂ) :
    ContDiffOn ℝ 2 (upperCoordinates (modelPower r)) UpperHalfPlane.upperHalfPlaneSet := by
  intro w hw
  have hpos : 0 < w.im := hw
  have hslit : (w.im : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa only [Complex.ofReal_re] using hpos))
  have hg : ContDiffAt ℝ 2 (fun v : ℂ => (v.im : ℂ)) w :=
    (Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).contDiffAt
  have hp : AnalyticAt ℂ (fun y : ℂ => y ^ (1 / 2 + Complex.I * r)) (w.im : ℂ) :=
    analyticAt_id.cpow analyticAt_const hslit
  have hpow : ContDiffAt ℂ 2 (fun y : ℂ => y ^ (1 / 2 + Complex.I * r)) (w.im : ℂ) :=
    hp.contDiffAt
  refine (((hpow.restrict_scalars ℝ).comp w hg).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw] with v hv
  change ((UpperHalfPlane.ofComplex v).im : ℂ) ^ (1 / 2 + Complex.I * r) =
    (v.im : ℂ) ^ (1 / 2 + Complex.I * r)
  simp only [UpperHalfPlane.ofComplex_apply_of_im_pos hv,
    ← UpperHalfPlane.coe_im (⟨v, hv⟩ : ℍ)]

theorem modelPower_ne_zero (r : ℂ) (z : ℍ) : modelPower r z ≠ 0 := by
  rw [modelPower, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr z.im_ne_zero)]
  exact Complex.exp_ne_zero _

theorem normalized_model_mean (r : ℂ) (z : ℍ) {R : ℝ} (hR : 0 < R)
    {f : ℍ → ℂ}
    (hf : ContDiffOn ℝ 2 (upperCoordinates f) UpperHalfPlane.upperHalfPlaneSet)
    (he : ∀ w ∈ ball z R, TauCeti.UpperHalfPlane.hyperbolicLaplacian f w = (1 / 4 + r ^ 2) * f w) :
    EqOn (circleAverage (diskFunction z f) 0)
      (fun t => (f z / modelPower r z) * circleAverage (diskFunction z (modelPower r)) 0 t)
      (Icc 0 (Real.tanh (R / 2))) := by
  let s := Real.tanh (R / 2)
  let a := f z / modelPower r z
  let m := circleAverage (diskFunction z (modelPower r)) 0
  let eigenvalue : ℂ := 1 / 4 + r ^ 2
  have hS : 0 < s := by
    simpa only [s, Real.tanh_zero] using
      (WPDiskEmbedding.tanh_lt_tanh_iff 0 (R / 2)).mpr (by positivity)
  have hS1 : s < 1 := Real.tanh_lt_one _
  have hs : Icc 0 s ⊆ Ioo (-1 : ℝ) 1 :=
    fun _ ht => ⟨(by norm_num : (-1 : ℝ) < 0).trans_le ht.1, ht.2.trans_lt hS1⟩
  have hm : ContDiffOn ℝ 2 m (Ioo (-1) 1) :=
    circleAverage_contDiffOn (diskFunction_contDiffOn z (modelPower_contDiffOn r))
  have hm0 : deriv m 0 = 0 := circleAverage_deriv_zero (diskFunction z (modelPower r))
  have hmEq : SolvesOn (coefficient eigenvalue) m (Ioo 0 s) :=
    circleAverage_solvesOn z (modelPower_contDiffOn r)
      (fun w _ => SphericalTransformEigenfunction.hyperbolicLaplacian_modelPower r w)
  have hsc : SolvesOn (coefficient eigenvalue) (fun t => a * m t) (Ioo 0 s) := by
    intro t ht
    have htU := hs (Ioo_subset_Icc_self ht)
    have hd : deriv (fun x => a * m x) =ᶠ[𝓝 t] (fun x => a * deriv m x) := by
      filter_upwards [isOpen_Ioo.mem_nhds htU] with x hx
      exact deriv_const_mul a ((hm.differentiableOn two_ne_zero x hx).differentiableAt
        (isOpen_Ioo.mem_nhds hx))
    have hm' : ContDiffOn ℝ 1 (deriv m) (Ioo (-1) 1) :=
      hm.deriv_of_isOpen isOpen_Ioo (by norm_num)
    have hd₂ := deriv_const_mul a ((hm'.differentiableOn_one t htU).differentiableAt
      (isOpen_Ioo.mem_nhds htU))
    rw [hd.deriv_eq, hd₂, hd.self_of_nhds]
    have h := hmEq t ht
    simp only [Complex.real_smul, smul_eq_mul] at h ⊢
    linear_combination a * h
  apply eqOn_of_same_origin_data isOpen_Ioo hs hS
    (circleAverage_contDiffOn (diskFunction_contDiffOn z hf)) (contDiffOn_const.mul hm)
    (coefficient_continuousOn eigenvalue hS1) (circleAverage_solvesOn z hf he) hsc
  · simp only [m, circleAverage_zero, diskFunction_zero, a]
    rw [div_mul_cancel₀ _ (modelPower_ne_zero r z)]
  · have h0 : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
    rw [circleAverage_deriv_zero (diskFunction z f),
      deriv_const_mul a ((hm.differentiableOn two_ne_zero 0 h0).differentiableAt
        (isOpen_Ioo.mem_nhds h0))]
    change 0 = a * deriv m 0
    rw [hm0, mul_zero]

/-- Selberg's mean-value step for the triangular kernel and the native hyperbolic volume. -/
theorem eigenfunction_multiplier {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R) (r : ℂ) (z : ℍ)
    (f : ℍ → ℂ) (hf : ContDiffOn ℝ 2 (upperCoordinates f) UpperHalfPlane.upperHalfPlaneSet)
    (he : ∀ w ∈ ball z R, TauCeti.UpperHalfPlane.hyperbolicLaplacian f w = (1 / 4 + r ^ 2) * f w) :
    (∫ w : ℍ, distanceProfile (triangular c R) (dist z w) * f w) =
      (∫ t : ℝ, (triangular c R t : ℂ) * phase r t) * f z := by
  let a := f z / modelPower r z
  have hmean := normalized_model_mean r z hR hf he
  have hmodel := AbelHalfTestModelMultiplier.model_multiplier hc hR r z
  have hm := integral_radial hc hR z (continuous_of_coordinates (modelPower_contDiffOn r))
  rw [hm] at hmodel
  rw [integral_radial hc hR z (continuous_of_coordinates hf)]
  calc
    _ = ∫ t in Ioo (0 : ℝ) (Real.tanh (R / 2)),
        a * (t • (radialWeight c R t * ((2 * Real.pi) •
          circleAverage (diskFunction z (modelPower r)) 0 t))) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      change t • (radialWeight c R t * ((2 * Real.pi) • circleAverage (diskFunction z f) 0 t)) =
        a * (t • (radialWeight c R t *
          ((2 * Real.pi) • circleAverage (diskFunction z (modelPower r)) 0 t)))
      rw [hmean (Ioo_subset_Icc_self ht)]
      simp only [Complex.real_smul]
      ring
    _ = _ := by
      rw [integral_const_mul, hmodel]
      let H : ℂ := ∫ t : ℝ, (triangular c R t : ℂ) * phase r t
      change a * (H * modelPower r z) = H * f z
      calc
        _ = H * (a * modelPower r z) := by ring
        _ = _ := by rw [show a * modelPower r z = f z from
          div_mul_cancel₀ _ (modelPower_ne_zero r z)]

end Bolza.SpectralTrace.EigenfunctionMultiplier
