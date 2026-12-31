/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SphericalTransformJacobian
import Bolza.SpectralTrace.SphericalTransformNormalization
import Bolza.SpectralTrace.SphericalTransformVolume
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! Obtain absolute convergence of the individual horocycle rows from native L². -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.ConvolutionLineTestRows

open MeasureTheory Set Metric
open scoped UpperHalfPlane
open SphericalTransformData SphericalTransformVolume SphericalTransformJacobian
  SphericalTransformNormalization

def row (Φ : ℝ → ℝ) (p : ℝ × ℝ) : ℂ := (Φ (abelArgument p.1 p.2) : ℂ)

theorem row_measurable {Φ : ℝ → ℝ} (hΦ : Measurable Φ) : Measurable (row Φ) := by
  unfold row abelArgument
  exact Complex.continuous_ofReal.measurable.comp (hΦ.comp (by fun_prop))

private theorem modelPower_zero (w : ℍ) : modelPower 0 w = (Real.sqrt w.im : ℂ) := by
  unfold modelPower
  rw [show (1 / 2 + Complex.I * (0 : ℂ)) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow w.im_pos.le (1 / 2), Real.sqrt_eq_rpow]

private theorem continuous_modelPower_zero : Continuous (modelPower 0) := by
  rw [show modelPower 0 = fun w : ℍ => (Real.sqrt w.im : ℂ) from funext modelPower_zero]
  exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp UpperHalfPlane.continuous_im)

theorem row_integrable {Φ : ℝ → ℝ} {R : ℝ}
    (hcut : ∀ z : ℍ, R < dist UpperHalfPlane.I z → Φ (pointPairArgument UpperHalfPlane.I z) = 0)
    (hLp : MemLp (fun z : ℍ => (Φ (pointPairArgument UpperHalfPlane.I z) : ℂ)) 2 volume) :
    Integrable (row Φ) ((volume : Measure ℝ).prod volume) := by
  let E := closedBall UpperHalfPlane.I R
  let μ : Measure ℍ := volume.restrict E
  have hcompact : IsCompact E := isCompact_closedBall _ _
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hcompact.measure_ne_top
  have hL1 : IntegrableOn (fun z : ℍ => (Φ (pointPairArgument UpperHalfPlane.I z) : ℂ)) E :=
    (hLp.mono_measure Measure.restrict_le_self).integrable (by norm_num)
  have hi : Integrable (fun z : ℍ => (radialKernel Φ UpperHalfPlane.I z : ℂ) * modelPower 0 z) := by
    apply (integrableOn_iff_integrable_of_support_subset ?_).mp
      (by simpa only [radialKernel, mul_comm] using
        hL1.continuousOn_mul continuous_modelPower_zero.continuousOn hcompact)
    intro z hz
    by_contra hout
    have hd : R < dist UpperHalfPlane.I z := by
      simpa [E, mem_closedBall, dist_comm] using hout
    apply hz
    change (Φ (pointPairArgument UpperHalfPlane.I z) : ℂ) * modelPower 0 z = 0
    rw [hcut z hd, Complex.ofReal_zero, zero_mul]
  rw [integrable_model_iff_planar, integrableOn_logChart_iff UpperHalfPlane.I] at hi
  have hmodel : modelPower 0 UpperHalfPlane.I = 1 := by
    rw [modelPower_zero, UpperHalfPlane.I_im, Real.sqrt_one, Complex.ofReal_one]
  simp only [planarIntegrand_logChart, hmodel, mul_one] at hi
  have hrow : Integrable (row Φ) (volume : Measure (ℝ × ℝ)) := by
    unfold row
    simpa only [transformedIntegrand, phase, mul_zero, zero_mul, Complex.exp_zero, mul_one] using hi
  rw [Measure.volume_eq_prod ℝ ℝ] at hrow
  exact hrow

end Bolza.SpectralTrace.ConvolutionLineTestRows
