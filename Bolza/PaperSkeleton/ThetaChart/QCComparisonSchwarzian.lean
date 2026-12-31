/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.HolomorphicCoverAction
import Bolza.KYBall.KYCoarseBranchSchwarzian
import Bolza.PaperSkeleton.ThetaChart.QCReflectedQuadratic

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ThetaChart.QCComparisonSchwarzian

open Filter WPNativeBolzaEvaluation
open ThinPartUniformizingAction (nativeSL2 nativeSL2_apply)
open WPNativeReflectedHarmonic (Lower mirrorUpper)
open WPNativeQuadraticPullback (upperExpression)
open WPNativeReflectedDeckAction
  (deckEquiv lowerExpression expression_apply mirrorDerivative actual_lower_analytic
    actual_lower_deriv actual_lower_derivative_ne_zero)
open KYBall.KYRatioSchwarzian (schwarzian logDerivative)
open KYBall.KYSchwarzianMobius (mobius)
open scoped Topology UpperHalfPlane MatrixGroups ComplexConjugate ContDiff Manifold

open private schwarzian_congr from Bolza.KYBall.KYCoarseBranchSchwarzian

/-- The reflected deck map of the actual reference cover is projective
in its lower-half-plane coordinate. -/
theorem lower_deck_schwarzian (G : Geometry) (g : G.group) (v : Lower) :
    schwarzian (lowerExpression (g : ℍ ≃ᵢ ℍ)) v.val = 0 := by
  let D := WPNativeComplexDeckAction.deckDiffeomorph G.projection G.localDiffeo G.group
    G.quotient G.projection_eq MeasurableFrame.canonicalCover G.rho G.compatible
    G.positive G.metric G.assembled G.pullback G.signBase G.signPositive g
  obtain ⟨a, ha⟩ := HolomorphicCoverAction.exists_nativeSL2 D
  change ∀ z : ℍ, (g : ℍ ≃ᵢ ℍ) z = nativeSL2 a z at ha
  have hOpen : IsOpen {w : ℂ | w.im < 0} :=
    isOpen_lt Complex.continuous_im continuous_const
  have hNear : lowerExpression (g : ℍ ≃ᵢ ℍ) =ᶠ[𝓝 v.val]
      mobius (a 0 0 : ℂ) (a 0 1 : ℂ) (a 1 0 : ℂ) (a 1 1 : ℂ) := by
    filter_upwards [hOpen.mem_nhds v.property] with w hw
    let z := mirrorUpper (⟨w, hw⟩ : Lower)
    change conj ((g : ℍ ≃ᵢ ℍ) (UpperHalfPlane.ofComplex (z : ℂ)) : ℂ) = _
    rw [UpperHalfPlane.ofComplex_apply, ha, nativeSL2_apply,
      UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [z, mirrorUpper, mobius, Algebra.algebraMap_self_apply, map_div₀,
      map_add, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  have hDen : (a 1 0 : ℂ) * v.val + (a 1 1 : ℂ) ≠ 0 := by
    intro hz
    apply UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ a) (mirrorUpper v)
    change (a 1 0 : ℂ) * (mirrorUpper v : ℂ) + (a 1 1 : ℂ) = 0
    simpa only [map_add, map_mul, Complex.conj_ofReal, map_zero, mirrorUpper] using
      congrArg conj hz
  have hDetReal : a 0 0 * a 1 1 - a 0 1 * a 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using a.property
  have hDet : (a 0 0 : ℂ) * (a 1 1 : ℂ) - (a 0 1 : ℂ) * (a 1 0 : ℂ) ≠ 0 :=
    ne_of_eq_of_ne (by exact_mod_cast hDetReal) one_ne_zero
  exact (schwarzian_congr hNear).trans
    (KYBall.KYSchwarzianMobius.schwarzian_mobius _ _ _ _ _ hDen hDet)

/-- A locally univalent comparison on the lower half-plane has an
automorphic Schwarzian when each reflected deck action is intertwined
locally with a regular complex Möbius map. -/
theorem deck_covariance (G : Geometry) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f {v : ℂ | v.im < 0})
    (hdf : ∀ v : Lower, deriv f v.val ≠ 0)
    (hProjective : ∀ (g : G.group) (v : Lower), ∃ a b c d : ℂ,
      c * f v.val + d ≠ 0 ∧ a * d - b * c ≠ 0 ∧
        (f ∘ lowerExpression (g : ℍ ≃ᵢ ℍ)) =ᶠ[𝓝 v.val] (mobius a b c d ∘ f)) :
    ∀ (g : G.group) (v : Lower),
      schwarzian f (deckEquiv (g : ℍ ≃ᵢ ℍ) v).val *
        mirrorDerivative (g : ℍ ≃ᵢ ℍ) v ^ 2 = schwarzian f v.val := by
  intro g v
  obtain ⟨a, b, c, d, hDen, hDet, hNear⟩ := hProjective g v
  have hAnalytic := actual_lower_analytic G.projection G.localDiffeo G.group G.quotient
    G.projection_eq MeasurableFrame.canonicalCover G.rho G.compatible G.positive
    G.metric G.assembled G.pullback G.signBase G.signPositive g v.val v.property
  have hd := actual_lower_deriv G.projection G.localDiffeo G.group G.quotient
    G.projection_eq MeasurableFrame.canonicalCover G.rho G.compatible G.positive
    G.metric G.assembled G.pullback G.signBase G.signPositive g v
  have hn := actual_lower_derivative_ne_zero G.projection G.localDiffeo G.group G.quotient
    G.projection_eq MeasurableFrame.canonicalCover G.rho G.compatible G.positive
    G.metric G.assembled G.pullback G.signBase G.signPositive g v
  have hComp := KYBall.KYSchwarzianComposition.comp
    (f := f) (g := lowerExpression (g : ℍ ≃ᵢ ℍ)) (z := v.val)
    (by rw [expression_apply]; exact hf _ (deckEquiv (g : ℍ ≃ᵢ ℍ) v).property)
    hAnalytic (by rw [expression_apply]; exact hdf _) (hd.trans_ne hn)
  rw [expression_apply, hd, lower_deck_schwarzian G g v, add_zero] at hComp
  exact hComp.symm.trans ((schwarzian_congr hNear).trans
    (KYBall.KYSchwarzianMobius.postcompose (hf _ v.property) (hdf v) hDen hDet))

/-- A weighted bound on the projectively equivariant comparison Schwarzian
supplies the native harmonic coefficient on the same reference metric. -/
theorem exists_coverCoefficient (G : Geometry) (hS : S_B) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f {v : ℂ | v.im < 0})
    (hdf : ∀ v : Lower, deriv f v.val ≠ 0)
    (hProjective : ∀ (g : G.group) (v : Lower), ∃ a b c d : ℂ,
      c * f v.val + d ≠ 0 ∧ a * d - b * c ≠ 0 ∧
        (f ∘ lowerExpression (g : ℍ ≃ᵢ ℍ)) =ᶠ[𝓝 v.val] (mobius a b c d ∘ f))
    (b : ℝ) (hb : ∀ v : Lower, v.val.im ^ 2 * ‖schwarzian f v.val‖ ≤ b) :
    ∃ F : WPNativeBeltramiComplex.fields G.rho,
      (∀ z : ℍ, QCNativeCoefficient.coverCoefficient G hS F z =
        (-2 : ℂ) * ((z.im ^ 2 : ℝ) : ℂ) * schwarzian f (conj (z : ℂ))) ∧
      ∀ z : ℍ, ‖QCNativeCoefficient.coverCoefficient G hS F z‖ ≤ 2 * b := by
  refine QCReflectedQuadratic.exists_coverCoefficient G hS (schwarzian f) ?_
    (deck_covariance G f hf hdf hProjective) b hb
  intro z hz
  have ha := hf z hz
  have hl : AnalyticAt ℂ (logDerivative (deriv f)) z :=
    ha.deriv.deriv.div ha.deriv (hdf ⟨z, hz⟩)
  exact (hl.deriv.sub ((hl.pow 2).div analyticAt_const (by norm_num))).differentiableAt.differentiableWithinAt

set_option pp.fullNames true in
#print axioms lower_deck_schwarzian
set_option pp.fullNames true in
#print axioms deck_covariance
set_option pp.fullNames true in
#print axioms exists_coverCoefficient

end Bolza.PaperSkeleton.ThetaChart.QCComparisonSchwarzian
