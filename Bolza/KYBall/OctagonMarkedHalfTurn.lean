/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonProperRotation
import Bolza.NativeChamberLabels
import Bolza.KYBall.OctagonAxisDescent
import Bolza.KYBall.OctagonMarkedAxisReflection

/-! Identify the arithmetic half-turn that exchanges the two positive
axis marks on the Bolza surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.OctagonMarkedHalfTurn

open GluedCurve Topology
open scoped UpperHalfPlane MatrixGroups
open R2AOctagonGenerators.MatrixBase (u)
open R2EOctagonBelyiSide.Points (center vertical)
open R2EOctagonBelyiSide.Action (XOct pOct)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient betaOct)
open R2EOctagonBelyiSide.SectorReflection (mirror)
open R2FMetricTransport.Base (BiholomorphicComparison)
open SpectralTrace.BolzaTriangleGeometryBase
open SpectralTrace.BolzaTriangleGeometryNormalizer (orientedGroup)
open SpectralTrace.BolzaTriangleGeometryQuotient (deckProjection)
open SpectralTrace.BolzaTriangleGeometryIndex (reduceDeck)
open SpectralTrace.BolzaTriangleGeometryDeckAction (curveDeckAction_projection)
open SpectralTrace.BolzaTriangleGeometrySphereAction (sphereAction_branch)
open SpectralTrace.NativeOctahedralRowsSphere (reducedSphereAction_reduceDeck)
open SpectralTrace.NativeOctahedralRowsCoordinates (sphereCoords sphereCoords_branch
  positiveMark sphereCoords_positiveMark)
open SpectralTrace.NativeOctahedralRowsRepresentation (rho rotationLinear_sphereCoords)
open WPNativeBolzaEvaluation (Geometry)

local notation "branch" => BranchProjection.branch
local notation "coord" => SphereGeneratorAction.coordinates
local notation "e" => Pi.basisFun ℝ (Fin 3)

theorem coe_edgeMotion (z : ℍ) : (edgeMotion z : ℂ) = -(u : ℂ) / (z : ℂ) := by
  have hscale : inverseEdgeHeight * u = edgeHeight := by
    rw [← edgeHeight_sq, pow_two, ← mul_assoc, mul_comm inverseEdgeHeight,
      edgeHeight_mul_inverse, one_mul]
  have hscaleC : (inverseEdgeHeight : ℂ) * (u : ℂ) = (edgeHeight : ℂ) := by
    exact_mod_cast hscale
  rw [edgeMotion, ThinPartUniformizingAction.nativeSL2_apply,
    UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [coe_edgeHalfTurn, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Algebra.algebraMap_self_apply,
    Complex.ofReal_zero, Complex.ofReal_neg, zero_mul, zero_add, add_zero]
  have hi : (inverseEdgeHeight : ℂ) ≠ 0 := by exact_mod_cast inverseEdgeHeight_pos.ne'
  apply (div_eq_div_iff (mul_ne_zero hi z.ne_zero) z.ne_zero).mpr
  rw [← hscaleC]
  ring

/-- The half-turn about height √u exchanges height 1 and height u. -/
theorem edgeMotion_center : edgeMotion center = R2EOctagonBelyiSide.Points.midpoint := by
  apply UpperHalfPlane.coe_injective
  rw [coe_edgeMotion, UpperHalfPlane.coe_I]
  change -(u : ℂ) / Complex.I = (u : ℂ) * Complex.I
  apply (div_eq_iff Complex.I_ne_zero).mpr
  rw [mul_assoc, Complex.I_mul_I, mul_neg, mul_one]

theorem edgeMotion_midpoint : edgeMotion R2EOctagonBelyiSide.Points.midpoint = center := by
  rw [← edgeMotion_center, ← IsometryEquiv.mul_apply, ← pow_two,
    edgeMotion_sq, IsometryEquiv.coe_one, id_eq]

private def edge : orientedGroup := ⟨edgeMotion, Subgroup.subset_closure (by simp)⟩

private theorem rho_project (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (z : ℍ) :
    rho F (reduceDeck (deckProjection edge))
      (coord (G.projection (OctagonMarkedDeveloping.comparisonIsometry G F z))) =
    coord (G.projection (OctagonMarkedDeveloping.comparisonIsometry G F (edgeMotion z))) := by
  rw [OctagonMarkedDeveloping.projection_comparisonIsometry,
    OctagonMarkedDeveloping.projection_comparisonIsometry,
    ← sphereCoords_branch, ← sphereCoords_branch]
  change rho F (reduceDeck (deckProjection edge))
    (sphereCoords (branch ((R2FMetricTransport.geometry F).projection z))) =
    sphereCoords (branch ((R2FMetricTransport.geometry F).projection ((edge : ℍ ≃ᵢ ℍ) z)))
  change SpectralTrace.NativeOctahedralRowsRepresentation.rotationLinear F
    (reduceDeck (deckProjection edge)) (sphereCoords (branch ((R2FMetricTransport.geometry F).projection z))) = _
  rw [rotationLinear_sphereCoords, reducedSphereAction_reduceDeck, sphereAction_branch,
    curveDeckAction_projection]

/-- For the comparison with axis marks 0 and 1, the half-turn sends
`(Z,X,Y)` to `(X,Z,-Y)` on the fixed native cover. -/
theorem coordinates_edgeMotion (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N))
    (hc : branch (F.homeomorph (pOct center)) = ((0 : ℂ) : OnePoint ℂ))
    (hm : branch (F.homeomorph (pOct R2EOctagonBelyiSide.Points.midpoint)) = ((1 : ℂ) : OnePoint ℂ)) (z : ℍ) :
    let v := coord (G.projection (OctagonMarkedDeveloping.comparisonIsometry G F z))
    coord (G.projection (OctagonMarkedDeveloping.comparisonIsometry G F (edgeMotion z))) =
      ![v 1, v 0, -v 2] := by
  have hz : coord (G.projection (OctagonMarkedDeveloping.comparisonIsometry G F center)) = e 0 := by
    rw [OctagonMarkedDeveloping.projection_comparisonIsometry, ← sphereCoords_branch, hc]
    exact sphereCoords_positiveMark 0
  have hx : coord (G.projection (OctagonMarkedDeveloping.comparisonIsometry G F R2EOctagonBelyiSide.Points.midpoint)) = e 1 := by
    rw [OctagonMarkedDeveloping.projection_comparisonIsometry, ← sphereCoords_branch, hm]
    exact sphereCoords_positiveMark 1
  have hZ := rho_project G F center
  rw [edgeMotion_center, hz, hx] at hZ
  have hX := rho_project G F R2EOctagonBelyiSide.Points.midpoint
  rw [edgeMotion_midpoint, hz, hx] at hX
  change coord (G.projection (OctagonMarkedDeveloping.comparisonIsometry G F (edgeMotion z))) = _
  rw [← rho_project G F z]
  exact OctagonProperRotation.exchange_rows F _ hZ hX _

/-- Once the imaginary-axis lift is identified with native reflection,
the circular mirror exchanges Z and X with no sign change. -/
theorem coordinates_circular_mirror (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N))
    (hc : branch (F.homeomorph (pOct center)) = ((0 : ℂ) : OnePoint ℂ))
    (hm : branch (F.homeomorph (pOct R2EOctagonBelyiSide.Points.midpoint)) = ((1 : ℂ) : OnePoint ℂ))
    {z : ℍ}
    (haxis : let v := coord (G.projection (OctagonMarkedDeveloping.comparisonIsometry G F z))
      coord (G.projection (OctagonMarkedDeveloping.comparisonIsometry G F
        (R2EOctagonBelyiSide.SectorReflection.mirror z))) = ![v 0, v 1, -v 2]) :
    let v := coord (G.projection (OctagonMarkedDeveloping.comparisonIsometry G F z))
    coord (G.projection (OctagonMarkedDeveloping.comparisonIsometry G F
      (edgeMotion (R2EOctagonBelyiSide.SectorReflection.mirror z)))) = ![v 1, v 0, v 2] := by
  dsimp only at haxis ⊢
  rw [coordinates_edgeMotion G F hc hm, haxis]
  simp

theorem circular_mirror_fixes {z : ℍ} (hz : Complex.normSq (z : ℂ) = u) :
    edgeMotion (mirror z) = z := by
  have hm : (mirror z : ℂ) = -(starRingEnd ℂ) (z : ℂ) := by
    apply Complex.ext <;> simp
  apply UpperHalfPlane.coe_injective
  simp only [coe_edgeMotion, hm, div_neg, neg_div, neg_neg]
  have hn : (starRingEnd ℂ) (z : ℂ) ≠ 0 :=
    (map_ne_zero (starRingEnd ℂ)).mpr z.ne_zero
  apply (div_eq_iff hn).mpr
  rw [Complex.mul_conj']
  rw [Complex.normSq_eq_norm_sq] at hz
  exact_mod_cast hz.symm

/-- Lift the arithmetic circle wall into the actual Z = X set once the
normalized coarse reflection has been supplied. -/
theorem marked_circle_face (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N))
    (hc : branch (F.homeomorph (pOct center)) = ((0 : ℂ) : OnePoint ℂ))
    (hm : branch (F.homeomorph (pOct R2EOctagonBelyiSide.Points.midpoint)) = ((1 : ℂ) : OnePoint ℂ))
    (D : XOct → XOct) (hD : Continuous D) (hDproj : ∀ z, D (pOct z) = pOct (mirror z))
    (hβ : ∀ x, betaOct N (D x) = GlobalReflection.lineAction (betaOct N x))
    {z : ℍ} (hz : Complex.normSq (z : ℂ) = u) :
    let v := coord (G.projection (OctagonMarkedDeveloping.comparisonIsometry G F z))
    v 0 = v 1 := by
  have hmid : mirror R2EOctagonBelyiSide.Points.midpoint = R2EOctagonBelyiSide.Points.midpoint := by
    apply UpperHalfPlane.ext_re_im
    · simp [R2EOctagonBelyiSide.Points.midpoint, R2EOctagonBelyiSide.CompactBisectors.vertical_re]
    · simp
  have hproj := OctagonMarkedAxisReflection.branch_reflection_of_beta F hm D hD
    ((hDproj R2EOctagonBelyiSide.Points.midpoint).trans (congrArg pOct hmid)) hβ (pOct z)
  rw [hDproj] at hproj
  have ha :
      coord (G.projection (OctagonMarkedDeveloping.comparisonIsometry G F (mirror z))) =
        ![coord (G.projection (OctagonMarkedDeveloping.comparisonIsometry G F z)) 0,
          coord (G.projection (OctagonMarkedDeveloping.comparisonIsometry G F z)) 1,
          -coord (G.projection (OctagonMarkedDeveloping.comparisonIsometry G F z)) 2] := by
    simp only [OctagonMarkedDeveloping.projection_comparisonIsometry]
    have he : coord (F.homeomorph (pOct (mirror z))) =
        coord (GlobalReflection.homeomorph (F.homeomorph (pOct z))) := by
      rw [← sphereCoords_branch, ← sphereCoords_branch, hproj]
      rw [show branch (GlobalReflection.homeomorph (F.homeomorph (pOct z))) =
        GlobalReflection.lineAction (branch (F.homeomorph (pOct z))) from
          GlobalReflection.branch_action _]
    rw [he]
    exact (NativeChamberLabels.reflection_coordinates _).trans (NativeChamberLabels.motion_LR _)
  have hs := coordinates_circular_mirror G F hc hm ha
  rw [circular_mirror_fixes hz] at hs
  exact congrFun hs 0

/-- The only reflection input is the Belyi conjugation law for the
literal imaginary-axis quotient map. -/
theorem marked_circle_face_of_beta (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N))
    (hc : branch (F.homeomorph (pOct center)) = ((0 : ℂ) : OnePoint ℂ))
    (hm : branch (F.homeomorph (pOct R2EOctagonBelyiSide.Points.midpoint)) = ((1 : ℂ) : OnePoint ℂ))
    (hβ : ∀ x, betaOct N (OctagonAxisDescent.axisQuotient x) =
      GlobalReflection.lineAction (betaOct N x))
    {z : ℍ} (hz : Complex.normSq (z : ℂ) = u) :
    let v := coord (G.projection (OctagonMarkedDeveloping.comparisonIsometry G F z))
    v 0 = v 1 :=
  marked_circle_face G F hc hm OctagonAxisDescent.axisQuotient
    OctagonAxisDescent.axisQuotient_continuous OctagonAxisDescent.axisQuotient_proj hβ hz

end Bolza.KYBall.OctagonMarkedHalfTurn

#print axioms Bolza.KYBall.OctagonMarkedHalfTurn.edgeMotion_center
#print axioms Bolza.KYBall.OctagonMarkedHalfTurn.edgeMotion_midpoint
#print axioms Bolza.KYBall.OctagonMarkedHalfTurn.coordinates_edgeMotion
#print axioms Bolza.KYBall.OctagonMarkedHalfTurn.coordinates_circular_mirror
#print axioms Bolza.KYBall.OctagonMarkedHalfTurn.marked_circle_face
#print axioms Bolza.KYBall.OctagonMarkedHalfTurn.marked_circle_face_of_beta
