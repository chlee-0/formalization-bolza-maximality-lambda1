/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EigenGradientChart
import Bolza.SpectralTrace.EigenTransportIntegral

noncomputable section

namespace Bolza.SpectralTrace.EigenGradientPatchIntegral

open GluedCurve MeasureTheory Set
open scoped UpperHalfPlane
open EigenRegularityCoordinates EigenRegularityNative EigenTransportChart EigenTransportIntegral
open EigenGradientChart
open WPNativeBolzaEvaluation (Geometry)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

/-- Transport a source load supported on the patch, then remove the area weight. -/
theorem integral_on_patch (G : Geometry) (z : ℍ) {s : Set Plane} (hs : s ⊆ sheet G z)
    (F : Space → ℝ) (f : Plane → ℝ)
    (hF : AEStronglyMeasurable F (nativeVolume G))
    (hzero : ∀ q ∉ source G z, F q = 0)
    (he : EqOn (fun p => density p * F (liftPoint G p)) f (sheet G z))
    (hf : ∀ p ∉ s, f p = 0) :
    (∫ q, F q ∂nativeVolume G) = ∫ p in s, f p := by
  calc
    _ = ∫ q in source G z, F q ∂nativeVolume G :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ = ∫ p in sheet G z, density p * F (liftPoint G p) :=
      source_integral G z F hF.restrict
    _ = ∫ p in sheet G z, f p := setIntegral_congr_fun (sheet_open G z).measurableSet he
    _ = ∫ p, f p := setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun p hp => hf p (fun h => hp (hs h)))
    _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero hf).symm

end Bolza.SpectralTrace.EigenGradientPatchIntegral
