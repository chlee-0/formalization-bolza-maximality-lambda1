/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Reference
import Bolza.WPNativeCoverMeasureTransport
import Bolza.SpectralTrace.EigenTransportArea

/-! Transport of native representative equalities to Euclidean
measure on a compactly contained upper-half-plane patch. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.NativeChartValue

open GluedCurve MeasureTheory Set TopologicalSpace
open scoped UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open SpectralTrace.EigenRegularityCoordinates (Plane coordinateLift upper)
open SpectralTrace.EigenTransportCoordinates (planePoint planePoint_openEmbedding planePoint_leftInverse)
open SpectralTrace.EigenTransportArea (planeArea planePoint_measurePreserving restrict_volume_le)

theorem lift_ae (G : Geometry) {f g : Space → ℝ}
    (h : f =ᵐ[BolzaSpectralInput.nativeVolume G] g)
    (Ω : Opens Plane) (hc : IsCompact (closure (Ω : Set Plane)))
    (hsub : closure (Ω : Set Plane) ⊆ upper) :
    coordinateLift (f ∘ G.projection) =ᵐ[volume.restrict (Ω : Set Plane)]
      coordinateLift (g ∘ G.projection) := by
  have hLift : f ∘ G.projection =ᵐ[(volume : Measure ℍ)] g ∘ G.projection :=
    WPNativeCoverMeasureTransport.ae_eq_pullback G.group G.disjoint G.projection
      G.quotient G.projection_eq G.metric G.localDiffeo G.pullback f g h
  have hplane : coordinateLift (f ∘ G.projection) =ᵐ[planeArea]
      coordinateLift (g ∘ G.projection) := ae_iff.mpr (by
    rw [← planePoint_measurePreserving.map_eq,
      planePoint_openEmbedding.measurableEmbedding.map_apply]
    apply ae_iff.mp
    filter_upwards [hLift] with z hz
    simpa only [coordinateLift, Function.comp_apply, planePoint_leftInverse] using hz)
  by_cases hnonempty : (Ω : Set Plane).Nonempty
  · obtain ⟨c, _, hle⟩ := restrict_volume_le Ω.isOpen.measurableSet subset_closure hc
      (hnonempty.mono subset_closure) hsub
    exact (Measure.absolutelyContinuous_of_le_smul hle).ae_eq (ae_restrict_of_ae hplane)
  · rw [Set.not_nonempty_iff_eq_empty.mp hnonempty, Measure.restrict_empty]
    exact (Measure.absolutelyContinuous_of_le (show (0 : Measure Plane) ≤ planeArea from bot_le)).ae_eq hplane

end Bolza.KYBall.NativeChartValue

#print axioms Bolza.KYBall.NativeChartValue.lift_ae
