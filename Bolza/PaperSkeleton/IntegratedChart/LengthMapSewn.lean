/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthMapSewing
import Bolza.PaperSkeleton.IntegratedChart.LengthOriented

/-! The analytic hexagon comparison and its fixed-twist sewing. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthMap

open HyperbolicPolygons.Hexagon
open HyperbolicPants.Gluing
open ThetaFamily.CuffCircle ThetaFamily.Double
open ThetaFamily.Dumbbell.DistortionDouble (doubleHomeomorph)
open ThetaChart.ProjectiveDeckCovariance (coeff)
open WPNativeBeltramiDifferential (antiPart linearPart realDet)
open WPNativeQuadraticPullback (upperExpression)
open MeasureTheory HalfLengths
open scoped BigOperators UpperHalfPlane NNReal

/-- The complete length distortion sum, with four congruent source hexagons. -/
def lengthSum (H J : HalfLengths) : ℝ :=
  ∑ s, ∫ x in openSq, ω s x * (num H J s x - 2 * H.J s x)

theorem lengthSum_nonneg (H J : HalfLengths) : 0 ≤ lengthSum H J := by
  obtain ⟨W, hW⟩ := H.exists_extension J
  obtain ⟨k, _, hk, hWk⟩ := exists_coeff_bound (H := H) (H' := J)
  have hIntegral : 0 ≤ ∫ z : ℍ in HyperbolicPolygons.Area.region H.native,
      distortion (fderiv ℝ W z) := by
    apply integral_nonneg_of_ae
    filter_upwards [hWk W hW] with z hz
    change 0 ≤ distortion (fderiv ℝ W z)
    unfold distortion
    apply div_nonneg (sq_nonneg _)
    apply sub_nonneg.mpr
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hz.2.2.trans hk.le) 2
  rw [(energy hW).2] at hIntegral
  change 0 ≤ (1 / 4 : ℝ) * lengthSum H J at hIntegral
  linarith

/-- The double uses the same map whose derivatives and distortion are
controlled on the source hexagon. The analytic conclusions apply to
any upper-half-plane lift agreeing there with the piece map. -/
theorem exists_sewn_length_map (H J : HalfLengths)
    (K K' : RightAngledHexagon)
    (hK : ∀ i, K.length (cuffIndex i) = H.a i)
    (hK' : ∀ i, K'.length (cuffIndex i) = J.a i)
    (oK : 0 < HyperbolicPolygons.FanCoverage.orientation K)
    (oK' : 0 < HyperbolicPolygons.FanCoverage.orientation K')
    (t : Fin 3 → ℝ) :
    let t' := fun i => period K' i / period K i * t i
    ∃ (L : Piece K ≃ₜ Piece K') (hSeam : ∀ p, L p ∈ seamSet K' ↔ p ∈ seamSet K)
      (F : Double K t ≃ₜ Double K' t') (k : ℝ) (C C' : ℝ≥0),
      (∀ b p, F (incl K t b p) = incl K' t' b (doubleHomeomorph L hSeam p)) ∧
      0 < k ∧ k < 1 ∧ LipschitzWith C L ∧ LipschitzWith C' L.symm ∧
      ∀ U : ℍ ≃ₜ ℍ, (∀ z : Piece K, U z.1 = (L z).1) →
        (∀ᵐ z : ℍ ∂(volume : Measure ℍ).restrict (HyperbolicPolygons.Area.region K),
            DifferentiableAt ℝ (upperExpression U) z ∧
            0 < realDet (fderiv ℝ (upperExpression U) z) ∧ ‖coeff U z‖ ≤ k) ∧
          IntegrableOn (CalibrationSum.distortion (coeff U)) (HyperbolicPolygons.Area.region K) ∧
          ∫ z : ℍ in HyperbolicPolygons.Area.region K, CalibrationSum.distortion (coeff U) z =
            1 / 4 * lengthSum H J := by
  obtain ⟨k, C, C', hk, hk', hmap⟩ := exists_oriented_length_map H J
  obtain ⟨_, _, _, L, _, _, _, hSide, hSeam, hDist, hLip, hInv, hEnergy⟩ :=
    hmap K K' hK hK' oK oK'
  obtain ⟨F, hF⟩ := LengthMapSewing.exists_sewn_homeomorph L hSeam
    (LengthMapSewing.half_apply L hSide hDist) t
  exact ⟨L, hSeam, F, k, C, C', hF, hk, hk', hLip, hInv, hEnergy⟩

end Bolza.PaperSkeleton.IntegratedChart.LengthMap

#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.lengthSum_nonneg
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.exists_sewn_length_map
