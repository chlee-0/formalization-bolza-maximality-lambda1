/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.AbelHalfTestCentreL2
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The compact triangular radial kernel integrates against a continuous
weight on the native upper half-plane. -/

noncomputable section

open MeasureTheory Metric Set
open scoped UpperHalfPlane

namespace Bolza.SpectralTrace.AbelHalfTestContinuousWeight

open AbelDistanceSupport (distanceProfile distanceProfile_eq_zero)
open AbelTriangularHalfTest (triangular triangular_eq_zero)

/-- Use the native `L²` estimate on the finite cutoff ball, where the
continuous weight is bounded. This includes the model power and a
continuous lifted eigenfunction. -/
theorem integrable_mul {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R) (z : ℍ)
    {f : ℍ → ℂ} (hf : Continuous f) :
    Integrable (fun w : ℍ => distanceProfile (triangular c R) (dist z w) * f w) volume := by
  let E := closedBall z R
  let μ : Measure ℍ := volume.restrict E
  let g : ℍ → ℂ := fun w => distanceProfile (triangular c R) (dist z w)
  have hcompact : IsCompact E := isCompact_closedBall z R
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hcompact.measure_ne_top
  have hLp : MemLp g 2 volume := AbelHalfTestCentreL2.memLp_at hc hR z
  have hL1 : IntegrableOn g E := (hLp.mono_measure Measure.restrict_le_self).integrable (by norm_num)
  have hOn : IntegrableOn (fun w => g w * f w) E := by
    simpa only [mul_comm] using hL1.continuousOn_mul hf.continuousOn hcompact
  apply (integrableOn_iff_integrable_of_support_subset ?_).mp hOn
  intro w hw
  by_contra hbad
  have hdist : R ≤ |dist z w| := by
    rw [abs_of_nonneg dist_nonneg, dist_comm]
    exact (lt_of_not_ge fun h => hbad (mem_closedBall.mpr h)).le
  exact hw (by
    change distanceProfile (triangular c R) (dist z w) * f w = 0
    rw [distanceProfile_eq_zero hR.le (fun _ hs => triangular_eq_zero hs) hdist, zero_mul])

end Bolza.SpectralTrace.AbelHalfTestContinuousWeight

#print axioms Bolza.SpectralTrace.AbelHalfTestContinuousWeight.integrable_mul
