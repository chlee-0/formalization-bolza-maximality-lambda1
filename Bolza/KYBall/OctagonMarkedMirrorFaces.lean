/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinCircularMirror
import Bolza.KYBall.OctagonMarkedHalfTurn
import Bolza.KYBall.OctagonNormalizedReflection
import Bolza.KYBall.OctagonQuarterMarking

/-! The marked imaginary-axis and circle wall laws on the fixed
Bolza geometry. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.OctagonMarkedMirrorFaces

open GluedCurve Topology
open scoped UpperHalfPlane ComplexConjugate
open R2AOctagonGenerators.MatrixBase (u)
open R2EOctagonBelyiSide.Points (center)
open R2EOctagonBelyiSide.Action (pOct r)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2EOctagonBelyiSide.SectorReflection (mirror)
open R2FMetricTransport.Base (BiholomorphicComparison)
open SpectralTrace.BolzaTriangleGeometryBase (edgeMotion)
open OctagonMarkedDeveloping (comparisonIsometry projection_comparisonIsometry)
open OctagonNormalizedReflection (betaOct_axisQuotient)
open OctagonAxisDescent (axisQuotient axisQuotient_continuous axisQuotient_proj axisQuotient_midpoint)
open SpectralTrace.NativeOctahedralRowsCoordinates (sphereCoords_branch)
open WPNativeBolzaEvaluation (Geometry)

local notation "branch" => BranchProjection.branch
local notation "coord" => SphereGeneratorAction.coordinates

theorem coordinates_axis (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N))
    (hm : branch (F.homeomorph (pOct R2EOctagonBelyiSide.Points.midpoint)) = ((1 : ℂ) : OnePoint ℂ)) (z : ℍ) :
    let v := coord (G.projection (comparisonIsometry G F z))
    coord (G.projection (comparisonIsometry G F (mirror z))) = ![v 0, v 1, -v 2] := by
  have ha := OctagonMarkedAxisReflection.branch_reflection_of_beta F hm axisQuotient
    axisQuotient_continuous axisQuotient_midpoint (betaOct_axisQuotient N) (pOct z)
  rw [axisQuotient_proj] at ha
  dsimp only
  simp only [projection_comparisonIsometry]
  have hCoord : coord (F.homeomorph (pOct (mirror z))) =
      coord (GlobalReflection.homeomorph (F.homeomorph (pOct z))) := by
    rw [← sphereCoords_branch, ← sphereCoords_branch, ha]
    rw [show branch (GlobalReflection.homeomorph (F.homeomorph (pOct z))) =
      GlobalReflection.lineAction (branch (F.homeomorph (pOct z))) from
        GlobalReflection.branch_action _]
  rw [hCoord]
  exact (NativeChamberLabels.reflection_coordinates _).trans (NativeChamberLabels.motion_LR _)

/-- The geodesic reflection used for integration is the marked centre turn
composed with reflection across the imaginary axis. -/
theorem circle_mirror_eq_edge_axis (z : ℍ) :
    KleinCircularMirror.mirror z = edgeMotion (mirror z) := by
  have hAxis : (mirror z : ℂ) = -conj (z : ℂ) := by
    apply Complex.ext <;> simp
  apply UpperHalfPlane.coe_injective
  simp only [KleinCircularMirror.coe_mirror, OctagonMarkedHalfTurn.coe_edgeMotion,
    hAxis, div_neg, neg_div, neg_neg]

/-- The integration mirror exchanges the two marked coordinates on its
circle wall and preserves the third coordinate. -/
theorem coordinates_circle_mirror (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N))
    (hc : branch (F.homeomorph (pOct center)) = ((0 : ℂ) : OnePoint ℂ))
    (hm : branch (F.homeomorph (pOct R2EOctagonBelyiSide.Points.midpoint)) = ((1 : ℂ) : OnePoint ℂ)) (z : ℍ) :
    let v := coord (G.projection (comparisonIsometry G F z))
    coord (G.projection (comparisonIsometry G F (KleinCircularMirror.mirror z))) =
      ![v 1, v 0, v 2] := by
  dsimp only
  rw [circle_mirror_eq_edge_axis]
  exact OctagonMarkedHalfTurn.coordinates_circular_mirror G F hc hm (coordinates_axis G F hm z)

/-- The fixed imaginary axis projects to the marked Y = 0 wall. -/
theorem y_zero (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N))
    (hm : branch (F.homeomorph (pOct R2EOctagonBelyiSide.Points.midpoint)) = ((1 : ℂ) : OnePoint ℂ))
    {z : ℍ} (hz : z.re = 0) :
    coord (G.projection (comparisonIsometry G F z)) 2 = 0 := by
  have hfix : mirror z = z := by
    apply UpperHalfPlane.ext_re_im
    · simp [hz]
    · simp
  have h := coordinates_axis G F hm z
  rw [hfix] at h
  have he : coord (G.projection (comparisonIsometry G F z)) 2 =
      -coord (G.projection (comparisonIsometry G F z)) 2 := congrFun h (2 : Fin 3)
  linarith only [he]

/-- The circle at squared modulus u projects to the marked Z = X wall
for the comparison with the two positive axis marks. -/
theorem z_eq_x (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N))
    (hc : branch (F.homeomorph (pOct center)) = ((0 : ℂ) : OnePoint ℂ))
    (hm : branch (F.homeomorph (pOct R2EOctagonBelyiSide.Points.midpoint)) = ((1 : ℂ) : OnePoint ℂ))
    {z : ℍ} (hz : Complex.normSq (z : ℂ) = u) :
    let v := coord (G.projection (comparisonIsometry G F z))
    v 0 = v 1 :=
  OctagonMarkedHalfTurn.marked_circle_face_of_beta G F hc hm (betaOct_axisQuotient N) hz

/-- On the arithmetic half-plane with positive real part, the
oblique mirror has X = −Y in the holomorphic marking. -/
theorem x_eq_neg_y (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N))
    (hm : branch (F.homeomorph (pOct R2EOctagonBelyiSide.Points.midpoint)) = ((1 : ℂ) : OnePoint ℂ))
    {z : ℍ} (hz : 2 * z.re =
      (Real.sqrt 2 - 1) * (Complex.normSq (z : ℂ) - 1)) :
    let v := coord (G.projection (comparisonIsometry G F z))
    v 1 = -v 2 := by
  have hRay : (r : ℍ ≃ᵢ ℍ) z = mirror z :=
    R2EOctagonBelyiSide.SectorReflection.positiveRay_eq_mirror
      (by simpa only [R2EOctagonBelyiSide.CompactBisectors.modulusSq_eq,
        Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, pow_two] using hz)
  have hAxis := coordinates_axis G F hm z
  rw [← hRay] at hAxis
  simp only [projection_comparisonIsometry] at hAxis
  rw [OctagonQuarterMarking.rotation_projects] at hAxis
  change coord (GlobalQuarter.quarter (F.homeomorph (pOct z))) = _ at hAxis
  rw [GlobalQuarter.coordinate_law] at hAxis
  dsimp only
  rw [projection_comparisonIsometry]
  exact (congrFun hAxis (1 : Fin 3)).symm

/-- Reflecting the arithmetic oblique mirror gives X = Y in the
positive marked octant. -/
theorem x_eq_y (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N))
    (hm : branch (F.homeomorph (pOct R2EOctagonBelyiSide.Points.midpoint)) = ((1 : ℂ) : OnePoint ℂ))
    {z : ℍ} (hz : 2 * z.re =
      -(Real.sqrt 2 - 1) * (Complex.normSq (z : ℂ) - 1)) :
    let v := coord (G.projection (comparisonIsometry G F z))
    v 1 = v 2 := by
  have hNorm : Complex.normSq (mirror z : ℂ) = Complex.normSq (z : ℂ) := by
    simpa only [R2EOctagonBelyiSide.CompactBisectors.modulusSq_eq,
      Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, pow_two] using
      R2EOctagonBelyiSide.SectorReflection.mirror_modulusSq z
  have hPos : 2 * (mirror z).re =
      (Real.sqrt 2 - 1) * (Complex.normSq (mirror z : ℂ) - 1) := by
    simp only [R2EOctagonBelyiSide.SectorReflection.mirror_re, hNorm, mul_neg, hz,
      neg_mul, neg_neg]
  have h := x_eq_neg_y G F hm hPos
  dsimp only at h ⊢
  rw [coordinates_axis G F hm] at h
  simpa using h

end Bolza.KYBall.OctagonMarkedMirrorFaces

#print axioms Bolza.KYBall.OctagonMarkedMirrorFaces.coordinates_axis
#print axioms Bolza.KYBall.OctagonMarkedMirrorFaces.circle_mirror_eq_edge_axis
#print axioms Bolza.KYBall.OctagonMarkedMirrorFaces.coordinates_circle_mirror
#print axioms Bolza.KYBall.OctagonMarkedMirrorFaces.y_zero
#print axioms Bolza.KYBall.OctagonMarkedMirrorFaces.z_eq_x
#print axioms Bolza.KYBall.OctagonMarkedMirrorFaces.x_eq_neg_y
#print axioms Bolza.KYBall.OctagonMarkedMirrorFaces.x_eq_y
