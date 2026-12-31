/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZCenteredSquare
import Bolza.KYBall.KYNativeZCenterNormalization
import Bolza.KYBall.KYNativeZPhysicalScale

/-! The normalized scale and the forward-square inverse belong to
the same marked family and ramified chart. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZBoundedInverse

open Set Filter Topology GluedCurve
open scoped UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open OctagonMarkedInterior (point)
open OctagonTriangleInteriors (reflectedRegion)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open NativeMarkedDiskCoframe (diskMap)
open KYSquareInverseGerm (ramifiedInverse)
open KYNativeZCenterNormalization (exists_scale_of_ramified_inverse)
open KYNativeZPhysicalScale (scale_bounds_of_center)
open KYNativeZCenteredSquare (on_square_of_center)

local notation "sheet" =>
  ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0
local notation "zeroChart" => CurveAtlas.chart false CurveAtlas.Kind.zero

/-- On the fixed marked sheet, the ramified inverse gives one scale
in the verified midpoint interval and the corresponding square germs. -/
theorem of_ramified_inverse (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (hc : CenterMark F) (hm : MidpointMark F)
    (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    (H : reflectedRegion ≃ₜ (sheet).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z))
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hf₁ : deriv f 0 ≠ 0)
    (hfOdd : (fun u => f (-u)) =ᶠ[𝓝 (0 : ℂ)] fun u => -f u)
    (hRay : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∃ x : ℝ, 0 < x ∧ f (t : ℂ) ^ 2 = (x : ℂ))
    (hSchwarz : ∃ᶠ u in 𝓝[≠] (0 : ℂ),
      KYRatioSchwarzian.schwarzian f u = KYRatioSchwarzian.schwarzian ramifiedInverse u)
    (hInv : (fun ζ => f (zeroChart (diskMap G F e ζ))) =ᶠ[𝓝 (0 : ℂ)] id) :
    ∃ C ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12 : ℝ),
      KYNativeZIntegral.MarkedInverseOnSquare G F e C := by
  have hMap : MapsTo (point G F ∘ e) reflectedRegion (sheet).source := by
    intro w hw
    change point G F (e w) ∈ (sheet).source
    rw [← hH ⟨w, hw⟩]
    exact (H ⟨w, hw⟩).property
  obtain ⟨C, hC, hCenter⟩ :=
    exists_scale_of_ramified_inverse G F e hc he f hf hf₁ hfOdd hRay hSchwarz hInv
  exact ⟨C, scale_bounds_of_center G F e C hc hm hC he hMap hCenter,
    on_square_of_center G F e C hc he H hH hCenter⟩

end Bolza.KYBall.KYNativeZBoundedInverse

#print axioms Bolza.KYBall.KYNativeZBoundedInverse.of_ramified_inverse
