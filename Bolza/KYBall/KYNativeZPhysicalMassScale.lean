/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZPhysicalSchwarzian

/-! Keep the marked starting germ together with the bounded physical scale.
The marked seed uses the same continued inverse as the native area proof. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZPhysicalMassScale

open Set Filter Topology GluedCurve
open scoped UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open OctagonTriangleInteriors (reflectedRegion)
open OctagonMarkedInterior (point)
open NativeMarkedInverseContinuation (chamber coordinate)
open KYInverseSchwarzRows (squareInverse)
open KYNativeZMarkedScale (markedInverse)

local notation "sheet" =>
  ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0

theorem exists_start (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (hc : CenterMark F) (hm : MidpointMark F)
    (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    (H : reflectedRegion ≃ₜ (sheet).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z)) :
    ∃ C ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12 : ℝ),
      ∃ ζ₀ ∈ chamber, squareInverse C ∘ coordinate G F e =ᶠ[𝓝 ζ₀] fun w : ℂ => w ^ 2 := by
  obtain ⟨hf, hd, hInv⟩ :=
    Classical.choose_spec (KYNativeZCenterInverse.exists_ramified_inverse G F e hc he)
  have hOdd := KYNativeZInverseOdd.odd_of_marked_inverse G F e hc he hf hd hInv
  have hRay := KYNativeZAxisRay.positive_ray G F e hc hm he hf hd hInv
  obtain ⟨C, hC, hCenter⟩ := KYNativeZCenterNormalization.exists_scale_of_ramified_inverse
    G F e hc he (markedInverse G F e hc he) hf hd hOdd hRay
    (KYNativeZPhysicalSchwarzian.frequently_matches_euler G F e hc he) hInv
  have hMap : MapsTo (point G F ∘ e) reflectedRegion (sheet).source := by
    intro w hw
    change point G F (e w) ∈ (sheet).source
    rw [← hH ⟨w, hw⟩]
    exact (H ⟨w, hw⟩).property
  obtain ⟨ζ₀, hζ₀⟩ := closure_nonempty_iff.mp
    (show (closure chamber).Nonempty from
      ⟨0, NativeMarkedInverseCenter.center_mem_closure_chamber⟩)
  exact ⟨C, KYNativeZPhysicalScale.scale_bounds_of_center G F e C hc hm hC he hMap hCenter,
    ζ₀, hζ₀, NativeMarkedInverseCenter.inverse_germ_on_chamber_of_center G F e C
      hc he hMap hCenter ζ₀ hζ₀⟩

end Bolza.KYBall.KYNativeZPhysicalMassScale

#print axioms Bolza.KYBall.KYNativeZPhysicalMassScale.exists_start
