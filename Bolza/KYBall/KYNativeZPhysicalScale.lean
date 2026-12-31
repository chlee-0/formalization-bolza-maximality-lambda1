/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZMidpointMark
import Bolza.KYBall.KYNativeZMidpointEnclosure
import Bolza.KYBall.NativeMarkedInverseCenter

/-! Evaluate the normalization of the centered marked inverse at the
order-two vertex. Both choices of first sheet have the same branch value. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZPhysicalScale

open Set Filter Topology GluedCurve
open scoped UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open ThinPartCayleySchwarz (toDisk)
open SpectralTrace.BolzaTriangleGeometryBase (edgeMidpoint)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open OctagonMarkedInterior (point)
open OctagonTriangleInteriors (reflectedRegion)
open NativeMarkedDiskCoframe (diskMap)
open NativeMarkedInverseCenter (inverse_germ_on_chamber_of_center)
open NativeMarkedInverseContinuation (inverse_value_at_finite_closure)
open KYNativeZMidpointMark (branch_at_midpoint midpoint_mem_closure)
open KYNativeZMidpointScale (scale_eq_of_midpoint)
open KYInverseSchwarzRows (squareInverse upperEuler lowerEuler)

local notation "sheet" =>
  ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0

theorem midpoint_inverse_of_center (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ) (C : ℝ)
    (hc : CenterMark F) (hm : MidpointMark F)
    (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    (hMap : MapsTo (point G F ∘ e) reflectedRegion (sheet).source)
    (hCenter : ∀ᶠ ζ in 𝓝 (0 : ℂ),
      squareInverse C ((CurveAtlas.chart false .zero (diskMap G F e ζ)) ^ 2) = ζ ^ 2) :
    squareInverse C (((Real.sqrt 2 - 1 : ℝ) : ℂ)) =
      toDisk UpperHalfPlane.I edgeMidpoint ^ 2 := by
  let χ : ℝ := Real.sqrt 2 - 1
  have hχ : 0 ≤ χ ∧ χ < 1 := by
    unfold χ
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    constructor <;> nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hAnalytic : (((χ : ℂ) ^ 4)).re < 1 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
    simpa only [one_pow] using
      pow_lt_pow_left₀ hχ.2 hχ.1 (show (4 : ℕ) ≠ 0 by decide)
  have hBranch : BranchProjection.branch (point G F (e edgeMidpoint)) =
      ((χ : ℂ) : OnePoint ℂ) := by
    rcases he with rfl | rfl
    · exact branch_at_midpoint G F hc hm
    · rw [OctagonFirstSheetImage.point_rotation G F, BranchProjection.branch_even]
      exact branch_at_midpoint G F hc hm
  exact inverse_value_at_finite_closure G F e C hMap
    (inverse_germ_on_chamber_of_center G F e C hc he hMap hCenter)
    midpoint_mem_closure hAnalytic hBranch

theorem scale_eq_of_center (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ) (C : ℝ)
    (hc : CenterMark F) (hm : MidpointMark F) (hC : 0 < C)
    (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    (hMap : MapsTo (point G F ∘ e) reflectedRegion (sheet).source)
    (hCenter : ∀ᶠ ζ in 𝓝 (0 : ℂ),
      squareInverse C ((CurveAtlas.chart false .zero (diskMap G F e ζ)) ^ 2) = ζ ^ 2) :
    C = (1 + Real.sqrt (2 - Real.sqrt 2)) ^ 2 *
      ((upperEuler (((Real.sqrt 2 - 1 : ℝ) : ℂ) ^ 4)).re /
        (lowerEuler (((Real.sqrt 2 - 1 : ℝ) : ℂ) ^ 4)).re) ^ 2 :=
  scale_eq_of_midpoint hC (midpoint_inverse_of_center G F e C hc hm he hMap hCenter)

theorem scale_bounds_of_center (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ) (C : ℝ)
    (hc : CenterMark F) (hm : MidpointMark F) (hC : 0 < C)
    (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    (hMap : MapsTo (point G F ∘ e) reflectedRegion (sheet).source)
    (hCenter : ∀ᶠ ζ in 𝓝 (0 : ℂ),
      squareInverse C ((CurveAtlas.chart false .zero (diskMap G F e ζ)) ^ 2) = ζ ^ 2) :
    C ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12 : ℝ) :=
  KYNativeZMidpointEnclosure.scale_bounds hC
    (midpoint_inverse_of_center G F e C hc hm he hMap hCenter)

end Bolza.KYBall.KYNativeZPhysicalScale

#print axioms Bolza.KYBall.KYNativeZPhysicalScale.scale_eq_of_center
#print axioms Bolza.KYBall.KYNativeZPhysicalScale.midpoint_inverse_of_center
#print axioms Bolza.KYBall.KYNativeZPhysicalScale.scale_bounds_of_center
