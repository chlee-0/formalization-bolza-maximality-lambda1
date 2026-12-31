/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonMarkedDeveloping
import Bolza.ThinPartCayleySchwarz

/-! The isometry in the marked chart is complex analytic. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.OctagonMarkedHolomorphic

open scoped UpperHalfPlane Manifold ContDiff
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)

local notation "CC" => 𝓘(ℂ, ℂ)

theorem comparison_holomorphic (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) :
    ContMDiff CC CC ω (OctagonMarkedDeveloping.comparisonIsometry G F : ℍ → ℍ) := by
  let G₀ := R2FMetricTransport.geometry F
  exact BolzaCoverUniqueness.cover_holomorphic G.projection
    (T3NativeWPCover.complex_localDiffeo G) G₀.projection
    (T3NativeWPCover.complex_localDiffeo G₀).contMDiff
    (OctagonMarkedDeveloping.comparisonIsometry G F).toHomeomorph
    (BolzaCoverUniqueness.witnessIsometry_project G G₀)

private theorem rotation_pow_holomorphic (n : ℕ) :
    ContMDiff CC CC ω (⇑(R2EOctagonBelyiSide.Action.rotation ^ n) : ℍ → ℍ) := by
  induction n with
  | zero =>
    change ContMDiff CC CC ω (id : ℍ → ℍ)
    exact contMDiff_id
  | succ n ih =>
    rw [pow_succ]
    exact ih.comp (ThinPartCayleySchwarz.sl2_holomorphic R2AOctagonGenerators.MatrixBase.R)

/-- Both adjustments allowed by the marking retain the complex orientation. -/
theorem marked_composition_holomorphic (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4) :
    ContMDiff CC CC ω ((OctagonMarkedDeveloping.comparisonIsometry G F : ℍ → ℍ) ∘ e) := by
  rcases he with rfl | rfl
  · exact comparison_holomorphic G F
  · exact (comparison_holomorphic G F).comp (rotation_pow_holomorphic 4)

end Bolza.KYBall.OctagonMarkedHolomorphic

#print axioms Bolza.KYBall.OctagonMarkedHolomorphic.comparison_holomorphic
#print axioms Bolza.KYBall.OctagonMarkedHolomorphic.marked_composition_holomorphic
