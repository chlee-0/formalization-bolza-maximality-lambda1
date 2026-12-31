/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeTrialFoldedMoments
import Bolza.KYBall.KleinOctagonChartBridge

/-! Transport the folded native moments through a marked first-sheet readout. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeKleinChamberMoments

open GluedCurve MeasureTheory Set
open scoped BigOperators ContDiff Manifold UpperHalfPlane
open ThinPartFermi (Plane)
open ThinPartCoordinateChambers (V)
open OctagonTrialFold (extend)
open KleinOctagonSquare (triangle)
open WPNativeBolzaEvaluation (Geometry)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinNativeVolume (areaDensity)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "crd" => SphereGeneratorAction.coordinates
local notation "T" => ThinPartRealModel.coordinates '' ThinPartChamberTopology.domain
local notation "sheet" => ThinPartPromotedSheets.charts NativeChamberFirstSheet.firstInclusion
  NativeChamberFirstSheet.firstInclusion_openEmbedding 0
local notation "gm" => NativeChamberRecordDensity.gramDensity

/-- Once the marked readout supplies the triangle bijection, volume law, and
pointwise column values, the same formula applies to trial mass and shifted load. -/
theorem folded_integral_of_triangle (G : Geometry) (seed : V → V) (i : Fin 3)
    (hInt : ∀ j : Fin 3, Integrable (fun p : Space => extend seed (crd p) j ^ 2)
      (BolzaSpectralInput.nativeVolume G))
    (k : Plane → Plane) (dk : Plane → Plane →L[ℝ] Plane)
    (hderiv : ∀ p ∈ triangle, HasFDerivWithinAt k (dk p) triangle p)
    (hbij : BijOn k triangle T)
    (hmetric : ∀ p ∈ triangle, |LinearMap.det (dk p).toLinearMap| * gm G (k p) =
      areaDensity p)
    (f : Plane → V)
    (hvalue : ∀ p ∈ triangle, seed (crd ((sheet).symm (k p))) = f p) :
    (∫ p, extend seed (crd p) i ^ 2 ∂BolzaSpectralInput.nativeVolume G) =
      32 * ∫ p in triangle, areaDensity p * ∑ j : Fin 3, f p j ^ 2 := by
  obtain ⟨H, _, hAnalytic, hLift, hsum⟩ :=
    NativeTrialFoldedMoments.first_sheet_integral G seed i hInt
  have hcoeff (p : Plane) (hp : p ∈ T) :
      ThinPartUniformizingCoefficient.coefficient H p = gm G p :=
    (NativeChamberRecordDensity.branch_coefficient G H hAnalytic hLift p hp).symm
  have hT : MeasurableSet T := by
    rw [← ThinPartPromotedSheets.charts_target NativeChamberFirstSheet.firstInclusion
      NativeChamberFirstSheet.firstInclusion_openEmbedding 0]
    exact (sheet).open_target.measurableSet
  have hm : MeasurableSet triangle := by unfold triangle; measurability
  rw [hsum]
  congr 1
  calc
    _ = ∫ p in T, gm G p * ∑ j : Fin 3, seed (crd ((sheet).symm p)) j ^ 2 := by
      apply setIntegral_congr_fun hT
      intro p hp
      dsimp only
      rw [hcoeff p hp]
    _ = ∫ p in triangle, |LinearMap.det (dk p).toLinearMap| *
        (gm G (k p) * ∑ j : Fin 3, seed (crd ((sheet).symm (k p))) j ^ 2) := by
      rw [← hbij.image_eq]
      exact integral_image_eq_integral_abs_det_fderiv_smul volume hm hderiv hbij.injOn _
    _ = _ := by
      apply setIntegral_congr_fun hm
      intro p hp
      dsimp only
      rw [← mul_assoc, hmetric p hp, hvalue p hp]

end Bolza.KYBall.NativeKleinChamberMoments

#print axioms Bolza.KYBall.NativeKleinChamberMoments.folded_integral_of_triangle
