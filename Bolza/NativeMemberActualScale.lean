/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.NativeMemberActualRegularity
import Bolza.NativeMemberDeckHeight
import Bolza.NativeMemberDeckRecognition

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Bolza.NativeMemberActualScale

open Complex GluedCurve NativeMemberCoverBers NativeMemberCoverBersChart NativeMemberDeckRecognition
open WPNativeBeltramiDifferential WPNativeBolzaEvaluation WPNativeQuadraticPullback
open scoped ComplexConjugate ContDiff Manifold Topology UpperHalfPlane

/-- The linear coefficient used in the metric scale is nonzero. -/
theorem linearPart_ne_zero (U : ℍ ≃ₜ ℍ) (z : ℍ) (μ : ℂ)
    (hU : DifferentiableAt ℝ (upperExpression U) (z : ℂ))
    (hInv : DifferentiableAt ℝ (upperExpression U.symm) (U z : ℂ))
    (hμ : antiPart (fderiv ℝ (upperExpression U) (z : ℂ)) =
      μ * linearPart (fderiv ℝ (upperExpression U) (z : ℂ))) :
    linearPart (fderiv ℝ (upperExpression U) (z : ℂ)) ≠ 0 :=
  NativeMemberBeltramiComposition.linearPart_ne_zero U z μ hU hInv hμ

private theorem chain_linearParts (U : ℍ ≃ₜ ℍ) (g k : ℍ ≃ᵢ ℍ) (z : ℍ)
    (hEq : ∀ w, k (U w) = U (g w))
    (hU : DifferentiableAt ℝ (upperExpression U) (z : ℂ))
    (hUg : DifferentiableAt ℝ (upperExpression U) (g z : ℂ))
    (hg : DifferentiableAt ℂ (upperExpression g) (z : ℂ))
    (hk : DifferentiableAt ℂ (upperExpression k) (U z : ℂ)) :
    linearPart (fderiv ℝ (upperExpression U) (g z : ℂ)) * deckDerivative g z =
      deckDerivative k (U z) * linearPart (fderiv ℝ (upperExpression U) (z : ℂ)) := by
  have hChain : upperExpression k ∘ upperExpression U =
      upperExpression U ∘ upperExpression g := by
    rw [← upperExpression_comp, ← upperExpression_comp]
    exact congrArg upperExpression (funext hEq)
  let L := fderiv ℝ (upperExpression U) (z : ℂ)
  let M := fderiv ℝ (upperExpression U) (g z : ℂ)
  have hRight (v : ℂ) : fderiv ℝ (upperExpression U ∘ upperExpression g) (z : ℂ) v =
      M (deckDerivative g z * v) := by
    rw [fderiv_comp (z : ℂ) (by simpa only [upperExpression_apply] using hUg)
      (hg.restrictScalars ℝ), ContinuousLinearMap.comp_apply, hg.fderiv_restrictScalars ℝ,
      upperExpression_apply]
    change M (fderiv ℂ (upperExpression g) (z : ℂ) v) = _
    rw [fderiv_eq_deriv_mul] <;> rfl
  have hLeft (v : ℂ) : fderiv ℝ (upperExpression k ∘ upperExpression U) (z : ℂ) v =
      deckDerivative k (U z) * L v := by
    have hk' : DifferentiableAt ℂ (upperExpression k) (upperExpression U (z : ℂ)) := by
      simpa only [upperExpression_apply] using hk
    rw [fderiv_comp (z : ℂ) (hk'.restrictScalars ℝ) hU,
      ContinuousLinearMap.comp_apply, hk'.fderiv_restrictScalars ℝ]
    change fderiv ℂ (upperExpression k) (upperExpression U (z : ℂ)) (L v) = _
    rw [upperExpression_apply, fderiv_eq_deriv_mul] <;> rfl
  have hMap (v : ℂ) : M (deckDerivative g z * v) = deckDerivative k (U z) * L v := by
    rw [← hRight, ← hLeft, hChain]
  have hCoeffs := coefficients_unique
    (fderiv ℝ (upperExpression U ∘ upperExpression g) (z : ℂ))
    (linearPart M * deckDerivative g z) (antiPart M * conj (deckDerivative g z)) (fun v => by
      rw [hRight, decomposition M, map_mul]
      ring)
  have hCoeffs' := coefficients_unique
    (fderiv ℝ (upperExpression U ∘ upperExpression g) (z : ℂ))
    (deckDerivative k (U z) * linearPart L) (deckDerivative k (U z) * antiPart L) (fun v => by
      rw [hRight, hMap, decomposition L]
      ring)
  exact hCoeffs.1.symm.trans hCoeffs'.1

set_option maxHeartbeats 1000000 in
/-- Descend the metric weight for the selected map using its actual deck conjugates. -/
theorem selected_metric_scale (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B)
    (hsmall : T3NativeAnalyticInputsBoundEq.bound x y < 1) :
    let U := memberReparametrize G x y hSB hsmall
    ∃ phi : Space → ℝ, ∀ z : ℍ, LocalMaximalityCurveMetric.weight phi (G.projection z) =
      normSq (linearPart (fderiv ℝ (upperExpression U) (z : ℂ))) * z.im ^ 2 / (U z).im ^ 2 := by
  dsimp only
  let U := memberReparametrize G x y hSB hsmall
  have h := NativeMemberActualRegularity.selected_reparametrization_germs G x y hSB hsmall
  have hU (z : ℍ) : DifferentiableAt ℝ (upperExpression U) (z : ℂ) :=
    (h z).1.differentiableAt
  have hInv (z : ℍ) : DifferentiableAt ℝ (upperExpression U.symm) (z : ℂ) :=
    (h z).2.1.differentiableAt
  let a (z : ℍ) := linearPart (fderiv ℝ (upperExpression U) (z : ℂ))
  have ha (z : ℍ) : a z ≠ 0 :=
    linearPart_ne_zero U z _ (hU z) (hInv (U z)) (h z).2.2
  have hDeck (γ : G.group) := native_conjugatedDeck_holomorphic_isometry
    G x y hSB hsmall U hU hInv (fun z => (h z).2.2) γ
  let k (γ : G.group) : ℍ ≃ᵢ ℍ := Classical.choose (hDeck γ)
  have hk (γ : G.group) := Classical.choose_spec (hDeck γ)
  let e (γ : G.group) (z : ℍ) := deckDerivative (k γ) (U z)
  apply NativeMemberMetricScale.exists_metric_scale G U a ha e
  · intro γ z
    exact chain_linearParts U (γ : ℍ ≃ᵢ ℍ) (k γ) z (hk γ).1 (hU z)
      (hU ((γ : ℍ ≃ᵢ ℍ) z))
      (member_base_deck_differentiable G γ z) ((hk γ).2 (U z))
  · intro γ z
    exact (NativeMemberDeckHeight.derivative_height (k γ) (U z) ((hk γ).2 (U z))).trans
      (congrArg (fun w : ℍ => w.im ^ 2) ((hk γ).1 z))

end Bolza.NativeMemberActualScale
