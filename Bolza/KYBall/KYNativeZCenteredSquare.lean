/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZInverseSquare
import Bolza.KYBall.NativeMarkedInverseCenter

/-! A single marked centered inverse law supplies the square-chart
inverse input for the signed native quadrature. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZCenteredSquare

open Set Filter Topology GluedCurve
open scoped UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open OctagonMarkedInterior (point)
open OctagonTriangleInteriors (reflectedRegion)
open KYInverseSchwarzRows (squareInverse)
open NativeMarkedDiskCoframe (diskMap)
open NativeMarkedClosedChamber (CenterMark)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open NativeMarkedInverseContinuation (chamber)
open NativeMarkedInverseCenter (center_mem_closure_chamber inverse_germ_on_chamber_of_center)

local notation "sheet" =>
  ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0

theorem on_square_of_center (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ) (C : ℝ)
    (hc : CenterMark F) (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    (H : reflectedRegion ≃ₜ (sheet).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z))
    (hCenter : ∀ᶠ ζ in 𝓝 (0 : ℂ),
      squareInverse C ((CurveAtlas.chart false .zero (diskMap G F e ζ)) ^ 2) = ζ ^ 2) :
    KYNativeZIntegral.MarkedInverseOnSquare G F e C := by
  have hMap : MapsTo (point G F ∘ e) reflectedRegion (sheet).source := by
    intro w hw
    change point G F (e w) ∈ (sheet).source
    have hEq : (H ⟨w, hw⟩ : Space) = point G F (e w) := hH ⟨w, hw⟩
    rw [← hEq]
    exact (H ⟨w, hw⟩).property
  obtain ⟨ζ, hζ⟩ := closure_nonempty_iff.mp
    (show (closure chamber).Nonempty from ⟨0, center_mem_closure_chamber⟩)
  exact KYNativeZInverseSquare.on_square G F e C he H hH hζ
    (inverse_germ_on_chamber_of_center G F e C hc he hMap hCenter ζ hζ)

end Bolza.KYBall.KYNativeZCenteredSquare

#print axioms Bolza.KYBall.KYNativeZCenteredSquare.on_square_of_center
