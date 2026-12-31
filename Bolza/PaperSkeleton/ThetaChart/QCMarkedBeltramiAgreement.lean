/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.NativeMemberBeltramiComposition
import Bolza.PaperSkeleton.ThetaChart.OrientedCoverReadout

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Bolza.PaperSkeleton.ThetaChart.QCMarkedBeltramiAgreement

open Complex Filter Model WPNativeBeltramiDifferential
open WPNativeQuadraticPullback (upperExpression upperExpression_apply upper_source_mem)
open scoped ComplexConjugate ContDiff Manifold Topology UpperHalfPlane

local notation "C" => 𝓘(ℂ, ℂ)

private theorem transition_holomorphic (U V : ℍ ≃ₜ ℍ) (μ : ℂ → ℂ)
    (hU : ∀ z : ℍ, DifferentiableAt ℝ (upperExpression U) (z : ℂ))
    (hUi : ∀ z : ℍ, DifferentiableAt ℝ (upperExpression U.symm) (z : ℂ))
    (hV : ∀ z : ℍ, DifferentiableAt ℝ (upperExpression V) (z : ℂ))
    (hEqU : ∀ z : ℍ, antiPart (fderiv ℝ (upperExpression U) (z : ℂ)) =
      μ (z : ℂ) * linearPart (fderiv ℝ (upperExpression U) (z : ℂ)))
    (hEqV : ∀ z : ℍ, antiPart (fderiv ℝ (upperExpression V) (z : ℂ)) =
      μ (z : ℂ) * linearPart (fderiv ℝ (upperExpression V) (z : ℂ)))
    (hSmall : ∀ z : ℍ, ‖μ (z : ℂ)‖ < 1) :
    ContMDiff C C ω (U.symm.trans V) := by
  let A := U.symm.trans V
  let F := upperExpression A
  have hTransition : F = upperExpression V ∘ upperExpression U.symm :=
    NativeMemberBeltramiComposition.upperExpression_comp V U.symm
  have hReal (w : ℍ) : DifferentiableAt ℝ F (w : ℂ) := by
    rw [hTransition]
    refine DifferentiableAt.comp (w : ℂ) ?_ (hUi w)
    rw [upperExpression_apply]
    exact hV (U.symm w)
  have hChain : F ∘ upperExpression U = upperExpression V := by
    rw [← NativeMemberBeltramiComposition.upperExpression_comp]
    apply congrArg upperExpression
    funext z
    change V (U.symm (U z)) = V z
    rw [U.symm_apply_apply]
  have hComplex (z : ℍ) : DifferentiableAt ℂ F (U z : ℂ) := by
    let P := fderiv ℝ (upperExpression U) (z : ℂ)
    let Q := fderiv ℝ (upperExpression V) (z : ℂ)
    let D := fderiv ℝ F (U z : ℂ)
    have hP : linearPart P ≠ 0 :=
      NativeMemberBeltramiComposition.linearPart_ne_zero U z _ (hU z) (hUi (U z)) (hEqU z)
    have hD : D.comp P = Q := by
      have hF : DifferentiableAt ℝ F (upperExpression U (z : ℂ)) := by
        rw [upperExpression_apply]
        exact hReal (U z)
      have h := congrArg (fun f : ℂ → ℂ => fderiv ℝ f (z : ℂ)) hChain
      rw [fderiv_comp _ hF (hU z), upperExpression_apply] at h
      exact h
    have hLinear (w : ℂ) : D w = (linearPart Q / linearPart P) * w := by
      obtain ⟨v, rfl⟩ :=
        (beltrami_bijective P _ _ (hEqU z) le_rfl (hSmall z) hP).2 w
      have hDP : D (P v) = Q v := DFunLike.congr_fun hD v
      rw [hDP, decomposition Q v, decomposition P v, hEqU z, hEqV z]
      field_simp [hP] <;> ring
    apply differentiableAt_complex_iff_differentiableAt_real.mpr
    refine ⟨hReal (U z), ?_⟩
    change D Complex.I = Complex.I • D 1
    rw [hLinear, hLinear, smul_eq_mul, mul_one, mul_comm]
  have hHol : AnalyticOnNhd ℂ F UpperHalfPlane.ofComplex.source := by
    apply DifferentiableOn.analyticOnNhd _ UpperHalfPlane.ofComplex.open_source
    intro w hw
    obtain ⟨z, hz⟩ := U.surjective (UpperHalfPlane.ofComplex w)
    have he : (U z : ℂ) = w := by
      rw [hz]
      exact UpperHalfPlane.ofComplex.left_inv hw
    exact (he ▸ hComplex z).differentiableWithinAt
  intro z
  have hPlane : ContMDiffAt C C ω F (z : ℂ) :=
    (hHol (z : ℂ) (upper_source_mem z)).contDiffAt.contMDiffAt
  have hPos : 0 < (F (z : ℂ)).im := by
    rw [show F = upperExpression A from rfl, upperExpression_apply]
    exact (A z).im_pos
  have hLift : ContMDiffAt C C ω (UpperHalfPlane.ofComplex : ℂ → ℍ) (F (z : ℂ)) :=
    UpperHalfPlane.contMDiffAt_ofComplex (n := ω) hPos
  have hAt : ContMDiffAt C C ω
      (UpperHalfPlane.ofComplex ∘ F ∘ ((↑) : ℍ → ℂ)) z := by
    apply hLift.comp z
    exact hPlane.comp z (UpperHalfPlane.contMDiff_coe z)
  have hMap : UpperHalfPlane.ofComplex ∘ F ∘ ((↑) : ℍ → ℂ) = (A : ℍ → ℍ) := by
    funext w
    simp only [Function.comp_apply, F, upperExpression_apply, UpperHalfPlane.ofComplex_apply]
  rwa [hMap] at hAt

/-- The transition between two marked representatives of a common pointwise
Beltrami coefficient preserves the oriented moduli class when both markings
pull back the projection fibers to the same relation. -/
theorem moduli_eq_of_marked_beltrami (X Y : GenusTwo) (U V : ℍ ≃ₜ ℍ) (μ : ℂ → ℂ)
    (hU : ∀ z : ℍ, DifferentiableAt ℝ (upperExpression U) (z : ℂ))
    (hUi : ∀ z : ℍ, DifferentiableAt ℝ (upperExpression U.symm) (z : ℂ))
    (hV : ∀ z : ℍ, DifferentiableAt ℝ (upperExpression V) (z : ℂ))
    (hVi : ∀ z : ℍ, DifferentiableAt ℝ (upperExpression V.symm) (z : ℂ))
    (hEqU : ∀ z : ℍ, antiPart (fderiv ℝ (upperExpression U) (z : ℂ)) =
      μ (z : ℂ) * linearPart (fderiv ℝ (upperExpression U) (z : ℂ)))
    (hEqV : ∀ z : ℍ, antiPart (fderiv ℝ (upperExpression V) (z : ℂ)) =
      μ (z : ℂ) * linearPart (fderiv ℝ (upperExpression V) (z : ℂ)))
    (hSmall : ∀ z : ℍ, ‖μ (z : ℂ)‖ < 1)
    (hMark : ∀ z w : ℍ, X.val.projection (U z) = X.val.projection (U w) ↔
      Y.val.projection (V z) = Y.val.projection (V w)) :
    moduliPoint X = moduliPoint Y := by
  let A : Diffeomorph C C ℍ ℍ ω :=
    { toEquiv := (U.symm.trans V).toEquiv
      contMDiff_toFun := transition_holomorphic U V μ hU hUi hV hEqU hEqV hSmall
      contMDiff_invFun := transition_holomorphic V U μ hV hVi hU hEqV hEqU hSmall }
  refine OrientedCoverReadout.moduliPoint_eq_of_biholomorphic_fibers X Y A (fun z w => ?_)
  have h := hMark (U.symm z) (U.symm w)
  rw [U.apply_symm_apply, U.apply_symm_apply] at h
  exact h

set_option pp.fullNames true in
#print axioms moduli_eq_of_marked_beltrami

end Bolza.PaperSkeleton.ThetaChart.QCMarkedBeltramiAgreement
