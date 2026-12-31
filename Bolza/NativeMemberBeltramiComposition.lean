/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.WPNativeBeltramiDifferential
public import Bolza.WPNativeQuadraticPullback

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeMemberBeltramiComposition

open Complex Filter WPNativeBeltramiDifferential WPNativeQuadraticPullback
open scoped Topology UpperHalfPlane

/-- Postcomposition with the conformal chart preserves the Beltrami equation
and multiplies the complex-linear part by the chart derivative. -/
theorem beltrami_postcompose (f g : ℂ → ℂ) (z μ : ℂ) (L : ℂ →L[ℝ] ℂ)
    (hf : HasFDerivAt f L z) (hg : DifferentiableAt ℂ g (f z))
    (hμ : antiPart L = μ * linearPart L) :
    let D := fderiv ℝ (g ∘ f) z
    linearPart D = deriv g (f z) * linearPart L ∧ antiPart D = μ * linearPart D := by
  let D := fderiv ℝ (g ∘ f) z
  change linearPart D = deriv g (f z) * linearPart L ∧ antiPart D = μ * linearPart D
  have h := coefficients_unique D (deriv g (f z) * linearPart L)
    (deriv g (f z) * antiPart L) (fun v => by
      change fderiv ℝ (g ∘ f) z v = _
      rw [fderiv_comp z (hg.restrictScalars ℝ) hf.differentiableAt,
        ContinuousLinearMap.comp_apply, hf.fderiv, hg.fderiv_restrictScalars ℝ]
      change fderiv ℂ g (f z) (L v) = _
      rw [fderiv_eq_deriv_mul, decomposition L v]
      ring)
  refine ⟨h.1, ?_⟩
  rw [h.2, h.1, hμ]
  ring

theorem upperExpression_comp (g f : ℍ → ℍ) :
    upperExpression (g ∘ f) = upperExpression g ∘ upperExpression f := by
  funext w
  change (g (f (UpperHalfPlane.ofComplex w)) : ℂ) =
    upperExpression g (f (UpperHalfPlane.ofComplex w) : ℂ)
  rw [upperExpression_apply]

/-- Differentiating the local inverse shows that the linear coefficient of
an invertible Beltrami differential cannot vanish. -/
theorem linearPart_ne_zero (U : ℍ ≃ₜ ℍ) (z : ℍ) (μ : ℂ)
    (hU : DifferentiableAt ℝ (upperExpression U) (z : ℂ))
    (hInv : DifferentiableAt ℝ (upperExpression U.symm) (U z : ℂ))
    (hμ : antiPart (fderiv ℝ (upperExpression U) (z : ℂ)) =
      μ * linearPart (fderiv ℝ (upperExpression U) (z : ℂ))) :
    linearPart (fderiv ℝ (upperExpression U) (z : ℂ)) ≠ 0 := by
  have hComp : upperExpression U.symm ∘ upperExpression U =ᶠ[𝓝 (z : ℂ)] id := by
    filter_upwards [UpperHalfPlane.ofComplex.open_source.mem_nhds (upper_source_mem z)] with v hv
    rw [← upperExpression_comp]
    change (U.symm (U (UpperHalfPlane.ofComplex v)) : ℂ) = v
    rw [U.symm_apply_apply]
    exact UpperHalfPlane.ofComplex.left_inv hv
  have hId : fderiv ℝ (upperExpression U.symm ∘ upperExpression U) (z : ℂ) =
      ContinuousLinearMap.id ℝ ℂ := by
    rw [hComp.fderiv_eq, fderiv_id]
  intro hZero
  have hL := zero_branch _ μ hμ hZero
  rw [fderiv_comp (z : ℂ) (by simpa only [upperExpression_apply] using hInv) hU, hL] at hId
  have h := DFunLike.congr_fun hId (1 : ℂ)
  simp only [ContinuousLinearMap.comp_apply, IsZeroApply.zero_apply, map_zero,
    ContinuousLinearMap.id_apply] at h
  exact zero_ne_one h

end Bolza.NativeMemberBeltramiComposition
