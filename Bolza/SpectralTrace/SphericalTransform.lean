/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SphericalTransformFourier
import Bolza.SpectralTrace.SphericalTransformJacobian
import Bolza.SpectralTrace.SphericalTransformNormalization
import Bolza.SpectralTrace.SphericalTransformVolume

/-!
# Hejhal's multiplier on the model power

Hejhal I, Proposition 4.1(e), printed pp. 17–18. The scalar is computed
on the explicit power `y^(1/2 + i r)` against the invariant upper-half-plane
measure. The Abel function is the one in Proposition 6.3, printed p. 26.

The native Bochner integral uses the measure formula in
`TauCeti.Analysis.Complex.UpperHalfPlane.Measure` at
`f98bd9c3c208db35fc8f57a4d28b8c152fb83008`.
The absolute-integrability transport uses `ThinPartFermiVolume.library_lintegral_real`.
The new coordinate calculation supplies the triangular Jacobian, the cancellation
of the real half-power and Fubini for compactly supported tests. The module
`SphericalTransformAbel` identifies the exact normalization in TauCeti's
dimension-one Abel transform, and `SphericalTransformEigenfunction` specializes
the existing strong Laplacian power law.
-/

noncomputable section

open MeasureTheory
open scoped UpperHalfPlane
open Bolza.SpectralTrace.SphericalTransformData
open Bolza.SpectralTrace.SphericalTransformFourier
open Bolza.SpectralTrace.SphericalTransformJacobian
open Bolza.SpectralTrace.SphericalTransformNormalization
open Bolza.SpectralTrace.SphericalTransformVolume

namespace Bolza.SpectralTrace.SphericalTransform

/-- Absolute integrability of the radial operator on the explicit model power. -/
theorem model_integrable {Φ : ℝ → ℝ} (hc : Continuous Φ) (hs : HasCompactSupport Φ)
    (r : ℂ) (z : ℍ) :
    Integrable (fun w : ℍ => (radialKernel Φ z w : ℂ) * modelPower r w) := by
  rw [integrable_model_iff_planar, integrableOn_logChart_iff z]
  simpa only [planarIntegrand_logChart] using
    (transformedIntegrand_integrable hc hs r).mul_const (modelPower r z)

/-- The radial operator on `y^(1/2 + i r)` acts by the Fourier transform
of the same `g` that occurs in the hyperbolic orbital integral. -/
theorem model_multiplier {Φ : ℝ → ℝ} (hc : Continuous Φ) (hs : HasCompactSupport Φ)
    (r : ℂ) (z : ℍ) :
    (∫ w : ℍ, (radialKernel Φ z w : ℂ) * modelPower r w) =
      h Φ r * modelPower r z := by
  rw [integral_model_eq_planar, integral_logChart z]
  simp only [planarIntegrand_logChart, integral_mul_const, integral_transformedIntegrand hc hs]

/-- The same model multiplier holds for an integrable weighted kernel whose
point-pair profile can be singular at the origin. -/
theorem model_multiplier_of_integrable (Φ : ℝ → ℝ) (r : ℂ) (z : ℍ)
    (hnative : Integrable (fun w : ℍ => (radialKernel Φ z w : ℂ) * modelPower r w)) :
    (∫ w : ℍ, (radialKernel Φ z w : ℂ) * modelPower r w) = h Φ r * modelPower r z := by
  rw [integrable_model_iff_planar, integrableOn_logChart_iff z] at hnative
  simp only [planarIntegrand_logChart] at hnative
  have hpow : modelPower r z ≠ 0 := by
    unfold modelPower
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr z.im_ne_zero)]
    exact Complex.exp_ne_zero _
  have hi : Integrable (transformedIntegrand Φ r) ((volume : Measure ℝ).prod volume) :=
    (integrable_mul_const_iff hpow.isUnit (transformedIntegrand Φ r)).mp hnative
  rw [integral_model_eq_planar, integral_logChart z]
  simp only [planarIntegrand_logChart, integral_mul_const, integral_transformedIntegrand_of_integrable hi]

/-- At `i` the model power is one, so the integral itself is the multiplier. -/
theorem model_multiplier_at_I {Φ : ℝ → ℝ} (hc : Continuous Φ) (hs : HasCompactSupport Φ)
    (r : ℂ) :
    (∫ w : ℍ, (radialKernel Φ UpperHalfPlane.I w : ℂ) * modelPower r w) = h Φ r := by
  simpa [modelPower] using model_multiplier hc hs r UpperHalfPlane.I

end Bolza.SpectralTrace.SphericalTransform
