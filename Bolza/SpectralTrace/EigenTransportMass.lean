/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EigenTransportRestriction
import Bolza.SpectralTrace.EigenTransportChart

noncomputable section

namespace Bolza.SpectralTrace.EigenTransportMass

open MeasureTheory Set TopologicalSpace
open scoped ENNReal UpperHalfPlane
open EigenRegularityCoordinates EigenTransportCoordinates EigenTransportArea EigenTransportChart EigenRegularityNative
open EigenTransportRestriction
open ThinPartAmbientCharts (branch)

variable (G : WPNativeBolzaEvaluation.Geometry)

/-- Local mass transport for the original scalar representative, in the
upper-half-plane coordinates and with the exact hyperbolic weight. -/
theorem lift_memLp_weighted (v : Lp ℝ 2 (nativeVolume G)) (z : ℍ) :
    MemLp (coordinateLift (fun w => v (G.projection w))) 2 (planeArea.restrict (sheet G z)) := by
  exact coordinateLift_memLp (lift_memLp_on_branch G v z)

/-- On a relatively compact branch patch the literal lift has Euclidean L² mass. -/
theorem lift_memLp_patch (v : Lp ℝ 2 (nativeVolume G)) (z : ℍ) (Ω : Opens Plane)
    (hc : IsCompact (closure (Ω : Set Plane))) (hn : (Ω : Set Plane).Nonempty)
    (hs : closure (Ω : Set Plane) ⊆ sheet G z) :
    MemLp (coordinateLift (fun w => v (G.projection w))) 2
      (volume.restrict (Ω : Set Plane)) := by
  obtain ⟨c, hc', hle⟩ := restrict_volume_le Ω.isOpen.measurableSet subset_closure hc
    (hn.mono subset_closure) (hs.trans (sheet_subset_upper G z))
  exact (((lift_memLp_weighted G v z).mono_measure
    (Measure.restrict_mono (subset_closure.trans hs) le_rfl)).smul_measure hc').mono_measure hle

end Bolza.SpectralTrace.EigenTransportMass
