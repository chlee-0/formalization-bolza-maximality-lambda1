/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZBoundedInverse
import Bolza.KYBall.KYNativeZCenterInverse
import Bolza.KYBall.KYNativeZInverseOdd
import Bolza.KYBall.KYNativeZAxisRay

/-! The actual inverse germ supplies the analytic and oddness inputs to the
bounded-square theorem, and the marked axis supplies its positive-ray law. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZMarkedScale

open Set Filter Topology GluedCurve
open scoped UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open OctagonMarkedInterior (point)
open OctagonTriangleInteriors (reflectedRegion)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open KYSquareInverseGerm (ramifiedInverse)

local notation "sheet" =>
  ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0
local notation "rot" => R2EOctagonBelyiSide.Action.rotation

/-- Choose the analytic germ that inverts the actual native zero-chart
readout. All uses take the same comparison and the same marked lift. -/
def markedInverse (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (hc : CenterMark F) (he : e = 1 ∨ e = rot ^ 4) : ℂ → ℂ :=
  Classical.choose (KYNativeZCenterInverse.exists_ramified_inverse G F e hc he)

/-- The marked first-sheet chart and the physical Schwarzian law give the
bounded square inverse with its midpoint scale enclosure. -/
theorem of_marked_inverse (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (hc : CenterMark F) (hm : MidpointMark F) (he : e = 1 ∨ e = rot ^ 4)
    (H : reflectedRegion ≃ₜ (sheet).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z))
    (hSchwarz : ∃ᶠ u in 𝓝[≠] (0 : ℂ),
      KYRatioSchwarzian.schwarzian (markedInverse G F e hc he) u =
        KYRatioSchwarzian.schwarzian ramifiedInverse u) :
    ∃ C ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12 : ℝ),
      KYNativeZIntegral.MarkedInverseOnSquare G F e C := by
  obtain ⟨hf, hd, hInv⟩ :=
    Classical.choose_spec (KYNativeZCenterInverse.exists_ramified_inverse G F e hc he)
  have hOdd := KYNativeZInverseOdd.odd_of_marked_inverse G F e hc he hf hd hInv
  have hRay := KYNativeZAxisRay.positive_ray G F e hc hm he hf hd hInv
  exact KYNativeZBoundedInverse.of_ramified_inverse G F e hc hm he H hH
    (markedInverse G F e hc he) hf hd hOdd hRay hSchwarz hInv

end Bolza.KYBall.KYNativeZMarkedScale

#print axioms Bolza.KYBall.KYNativeZMarkedScale.of_marked_inverse
