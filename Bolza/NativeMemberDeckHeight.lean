/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeMemberMetricTransport
public import Bolza.ThinPartIsometryAnalytic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Bolza.NativeMemberDeckHeight

open Complex WPNativeQuadraticPullback
open scoped ContDiff InnerProductSpace Manifold UpperHalfPlane

local notation "CR" => 𝓘(ℝ, ℂ)

/-- The complex derivative of a holomorphic hyperbolic isometry realizes
the hyperbolic height law in the exact upper-half-plane coordinate. -/
theorem derivative_height (g : ℍ ≃ᵢ ℍ) (z : ℍ)
    (hHol : DifferentiableAt ℂ (upperExpression g) (z : ℂ)) :
    normSq (deckDerivative g z) * z.im ^ 2 = (g z).im ^ 2 := by
  let v : TangentSpace CR z := (ThinPartFermiCovering.complexTangent z).symm 1
  have hv : ThinPartFermiCovering.complexTangent z v = 1 :=
    (ThinPartFermiCovering.complexTangent z).apply_symm_apply 1
  have hDiff : MDifferentiableAt CR CR (g : ℍ → ℍ) z :=
    (ThinPartIsometryAnalytic.isometry_analytic g z).mdifferentiableAt (by simp)
  have hPlane := NativeMemberMetricTransport.plane_derivative_apply (g : ℍ → ℍ)
    z v hDiff (hHol.restrictScalars ℝ)
  rw [hv, hHol.fderiv_restrictScalars ℝ] at hPlane
  simp only [ContinuousLinearMap.coe_restrictScalars', fderiv_eq_deriv_mul, mul_one] at hPlane
  change deckDerivative g z =
    ThinPartFermiCovering.complexTangent (g z) (mfderiv CR CR (g : ℍ → ℍ) z v) at hPlane
  have hM := ThinPartIsometryAnalytic.tangent_metric g z v v
  simp only [ThinPartFermiCovering.realTangent, ContinuousLinearEquiv.trans_apply,
    ← hPlane, hv] at hM
  have hMetric (w : ℍ) (a : ℂ) :
      ThinPartFermi.upperMetric w (Complex.equivRealProdCLM a) (Complex.equivRealProdCLM a) =
        normSq a / w.im ^ 2 := by
    change (a.re * a.re + a.im * a.im) / w.im ^ 2 = _
    rw [Complex.normSq_apply]
  rw [hMetric, hMetric, Complex.normSq_one] at hM
  have h := (div_eq_div_iff (pow_ne_zero 2 (g z).im_ne_zero)
    (pow_ne_zero 2 z.im_ne_zero)).mp hM
  simpa only [one_mul] using h

end Bolza.NativeMemberDeckHeight
