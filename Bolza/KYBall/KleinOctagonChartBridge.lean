/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinOctagonSquare
import Bolza.KYBall.SignedAlphaReadout
import Bolza.NativeChamberRecordDensity

/-! Compose the KY square parametrization with a marked octagon coordinate. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KleinOctagonChartBridge

open Set
open scoped BigOperators
open KleinOctagonSquare
open SignedAlphaReadout (OctagonChart)
open PaperSkeleton.SurfaceTheta.DoubleTrial

local notation "Plane" => ThinPartFermi.Plane
local notation "S" => TrialCertificate.SquareChart.square
local notation "T" => ThinPartRealModel.coordinates '' ThinPartChamberTopology.domain

/-- An inverse octagon coordinate on the Klein triangle gives the
square-to-stereographic chart required by the signed readout. -/
def chartOfTriangle (f : Plane → Plane) (df : Plane → Plane →L[ℝ] Plane)
    (hderiv : ∀ p ∈ triangle, HasFDerivWithinAt f (df p) triangle p)
    (hbij : BijOn f triangle T) : OctagonChart where
  point := f ∘ point
  differential := fun x => (df (point x)).comp (differential x)
  hasFDeriv := by
    intro x hx
    exact (hderiv _ (point_bijOn.mapsTo hx)).comp x
      (point_hasFDerivAt x).hasFDerivWithinAt point_bijOn.mapsTo
  injectiveOn := by
    intro x hx y hy he
    exact point_bijOn.injOn hx hy
      (hbij.injOn (point_bijOn.mapsTo hx) (point_bijOn.mapsTo hy) he)
  image_eq := by
    rw [Set.image_comp, point_bijOn.image_eq, hbij.image_eq]

/-- The positive determinant from the square to the Klein triangle
multiplies the absolute determinant of the inverse octagon coordinate. -/
theorem chartOfTriangle_jacobian (f : Plane → Plane) (df : Plane → Plane →L[ℝ] Plane)
    (hderiv : ∀ p ∈ triangle, HasFDerivWithinAt f (df p) triangle p)
    (hbij : BijOn f triangle T) (x : Plane) (hx : x ∈ S) :
    (chartOfTriangle f df hderiv hbij).jacobian x =
      |LinearMap.det (df (point x)).toLinearMap| * (chi ^ 2 * x.1) := by
  change |LinearMap.det ((df (point x)).toLinearMap.comp (differential x).toLinearMap)| = _
  have hxpos : 0 < x.1 := hx.1.1
  rw [LinearMap.det_comp, determinant, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg chi) hxpos.le)]

/-- The determinant-weighted native Gram density in the quadrature chart.
The metric identity is imposed on the inverse map from the Klein triangle. -/
theorem chartOfTriangle_area_weight (G : WPNativeBolzaEvaluation.Geometry)
    (f : Plane → Plane) (df : Plane → Plane →L[ℝ] Plane)
    (hderiv : ∀ p ∈ triangle, HasFDerivWithinAt f (df p) triangle p)
    (hbij : BijOn f triangle T)
    (hmetric : ∀ p ∈ triangle,
      |LinearMap.det (df p).toLinearMap| * NativeChamberRecordDensity.gramDensity G (f p) =
        KleinNativeVolume.areaDensity p)
    (x : Plane) (hx : x ∈ S) :
    (chartOfTriangle f df hderiv hbij).jacobian x *
      NativeChamberRecordDensity.gramDensity G ((chartOfTriangle f df hderiv hbij).point x) =
      chi ^ 2 * x.1 / (KleinDensity.d (point x) * Real.sqrt (KleinDensity.d (point x))) := by
  rw [chartOfTriangle_jacobian f df hderiv hbij x hx]
  change (|LinearMap.det (df (point x)).toLinearMap| * (chi ^ 2 * x.1)) *
    NativeChamberRecordDensity.gramDensity G (f (point x)) = _
  rw [mul_comm _ (chi ^ 2 * x.1), mul_assoc, hmetric (point x) (point_bijOn.mapsTo hx)]
  exact (determinant x ▸ area_weight x)

/-- The signed square density follows from the geometric area law on
the Klein triangle and the normalized pointwise cyclic contraction. -/
theorem chartOfTriangle_signed_density (G : WPNativeBolzaEvaluation.Geometry)
    (f : Plane → Plane) (df : Plane → Plane →L[ℝ] Plane)
    (hderiv : ∀ p ∈ triangle, HasFDerivWithinAt f (df p) triangle p)
    (hbij : BijOn f triangle T)
    (hmetric : ∀ p ∈ triangle,
      |LinearMap.det (df p).toLinearMap| * NativeChamberRecordDensity.gramDensity G (f p) =
        KleinNativeVolume.areaDensity p)
    (F : Plane → ℝ) (eta Rf : Plane → Fin 3 → ℂ)
    (hval : ∀ x ∈ S, F (f (point x)) =
      (1 / 3 : ℝ) * ∑ i : Fin 3, -2 * (Complex.I * eta x (i + 2) * Rf x i * Rf x (i + 1)).re)
    (x : Plane) (hx : x ∈ S) :
    let chart := chartOfTriangle f df hderiv hbij
    chart.jacobian x * (96 * (NativeChamberRecordDensity.gramDensity G (chart.point x) *
      F (chart.point x))) = SignedAlphaReadout.squareDensity eta Rf x := by
  let chart := chartOfTriangle f df hderiv hbij
  change chart.jacobian x *
    (96 * (NativeChamberRecordDensity.gramDensity G (f (point x)) * F (f (point x)))) = _
  have hdefect : KleinDensity.d (point x) =
      1 - (Real.sqrt chi * x.1) ^ 2 - (chi * Real.sqrt chi * x.1 * x.2) ^ 2 := by
    unfold KleinDensity.d point
    dsimp only
    ring
  calc
    _ = 96 * (chart.jacobian x * NativeChamberRecordDensity.gramDensity G (f (point x))) *
        F (f (point x)) := by ring
    _ = _ := by
      rw [show chart.jacobian x * NativeChamberRecordDensity.gramDensity G (f (point x)) =
        chi ^ 2 * x.1 / (KleinDensity.d (point x) * Real.sqrt (KleinDensity.d (point x))) from
        chartOfTriangle_area_weight G f df hderiv hbij hmetric x hx, hval x hx, hdefect]
      let D := 1 - (Real.sqrt chi * x.1) ^ 2 - (chi * Real.sqrt chi * x.1 * x.2) ^ 2
      let C := (1 / 3 : ℝ) *
        ∑ i : Fin 3, -2 * (Complex.I * eta x (i + 2) * Rf x i * Rf x (i + 1)).re
      change 96 * (chi ^ 2 * x.1 / (D * Real.sqrt D)) * C =
        (96 * chi ^ 2 * x.1 / (D * Real.sqrt D)) * C
      simp only [div_eq_mul_inv, mul_assoc]

end Bolza.KYBall.KleinOctagonChartBridge

#print axioms Bolza.KYBall.KleinOctagonChartBridge.chartOfTriangle
#print axioms Bolza.KYBall.KleinOctagonChartBridge.chartOfTriangle_jacobian
#print axioms Bolza.KYBall.KleinOctagonChartBridge.chartOfTriangle_area_weight
#print axioms Bolza.KYBall.KleinOctagonChartBridge.chartOfTriangle_signed_density
