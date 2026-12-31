/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.AbelHalfTestBeta
import Bolza.SpectralTrace.AbelHalfTestContinuousWeight
import Bolza.SpectralTrace.SphericalTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The literal triangular inverse acts on the upper-half-plane model power
by the Fourier integral of the triangular line test. -/

noncomputable section

open MeasureTheory
open scoped UpperHalfPlane

namespace Bolza.SpectralTrace.AbelHalfTestModelMultiplier

open AbelDistanceSupport (distanceProfile)
open AbelInversionBasic (phi)
open AbelInversionTest (pointPairArg testQ)
open AbelTriangularHalfTest (triangular)
open SphericalTransformData

private theorem argument_eq (z w : ℍ) : pointPairArgument z w = pointPairArg (dist z w) := by
  rw [pointPairArg, UpperHalfPlane.cosh_dist']
  simp only [pointPairArgument, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  field_simp [z.im_ne_zero, w.im_ne_zero] <;> ring

private theorem continuous_modelPower (r : ℂ) : Continuous (modelPower r) := by
  rw [continuous_iff_continuousAt]
  intro w
  have hslit : (w.im : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa only [Complex.ofReal_re] using w.im_pos))
  have hp : ContinuousAt (fun y : ℂ => y ^ (1 / 2 + Complex.I * r)) (w.im : ℂ) :=
    continuousAt_cpow_const hslit
  exact hp.comp (f := fun q : ℍ => (q.im : ℂ))
    (Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).continuousAt

/-- The multiplier of the actual logarithmically singular kernel. -/
theorem model_multiplier {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R) (r : ℂ) (z : ℍ) :
    (∫ w : ℍ, distanceProfile (triangular c R) (dist z w) * modelPower r w) =
      (∫ t : ℝ, (triangular c R t : ℂ) * phase r t) * modelPower r z := by
  let Φ := phi (testQ (triangular c R))
  have hkernel (w : ℍ) : (radialKernel Φ z w : ℂ) = distanceProfile (triangular c R) (dist z w) := by
    simp only [radialKernel, argument_eq, distanceProfile, Φ]
  have hi : Integrable (fun w : ℍ => (radialKernel Φ z w : ℂ) * modelPower r w) := by
    simp_rw [hkernel]
    exact AbelHalfTestContinuousWeight.integrable_mul hc hR z (continuous_modelPower r)
  have hline : h Φ r = ∫ t : ℝ, (triangular c R t : ℂ) * phase r t := by
    apply integral_congr_ae
    filter_upwards [AbelHalfTestBeta.integral_horocycle_ae hc hR.le] with t ht
    change g Φ t = triangular c R t at ht
    change (g Φ t : ℂ) * phase r t = (triangular c R t : ℂ) * phase r t
    rw [ht]
  simpa only [hkernel, hline] using SphericalTransform.model_multiplier_of_integrable Φ r z hi

end Bolza.SpectralTrace.AbelHalfTestModelMultiplier

#print axioms Bolza.SpectralTrace.AbelHalfTestModelMultiplier.model_multiplier
