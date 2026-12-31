/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonMarkedInterior
import Bolza.KYBall.OctagonTrialColumns

/-! The oblique reflection in the native marking and in the trial's Klein coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.OctagonMarkedOblique

open scoped UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open OctagonMarkedInterior (point)
open OctagonMarkedDeveloping (comparisonIsometry projection_comparisonIsometry)
open OctagonMarkedMirrorFaces (coordinates_axis)
open KleinOctagonMirrors (coordinates)
open OctagonTrialColumns (swapXY)
open R2EOctagonBelyiSide.Action (pOct r)
open R2EOctagonBelyiSide.Points (midpoint)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2EOctagonBelyiSide.SectorReflection (mirror mirror_modulusSq)
open R2EOctagonBelyiSide.CompactBisectors (axisRatio modulusSq)
open R2EOctagonBelyiSide.TriangleSector (axisRatio_r axisRatio_r_inv)
open R2FMetricTransport.Base (BiholomorphicComparison)

local notation "coord" => SphereGeneratorAction.coordinates

/-- Reflection across the X = Y face of the reflected triangle. -/
def reflectedOblique (z : ℍ) : ℍ := (r : ℍ ≃ᵢ ℍ) (mirror z)

theorem coordinates_reflectedOblique (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N))
    (hm : BranchProjection.branch (F.homeomorph (pOct midpoint)) = ((1 : ℂ) : OnePoint ℂ)) (z : ℍ) :
    let v := coord (point G F z)
    coord (point G F (reflectedOblique z)) = ![v 0, v 2, v 1] := by
  dsimp only
  have hTurn (w : ℍ) : coord (point G F ((r : ℍ ≃ᵢ ℍ) w)) =
      ![coord (point G F w) 0, -coord (point G F w) 2, coord (point G F w) 1] := by
    simp only [point, projection_comparisonIsometry, OctagonQuarterMarking.rotation_projects]
    exact GlobalQuarter.coordinate_law _
  unfold reflectedOblique
  rw [hTurn]
  have hAxis := coordinates_axis G F hm z
  change coord (point G F (mirror z)) =
    ![coord (point G F z) 0, coord (point G F z) 1, -coord (point G F z) 2] at hAxis
  rw [hAxis]
  funext i
  fin_cases i <;> simp

private def transverse (z : ℍ) : ℝ := 2 * z.re / (modulusSq z + 1)

private theorem coordinates_pair (z : ℍ) : coordinates z = (axisRatio z, transverse z) :=
  KleinOctagonMirrors.coordinates_eq z

private theorem axis_mirror (z : ℍ) : axisRatio (mirror z) = axisRatio z := by
  rw [axisRatio, mirror_modulusSq]
  rfl

private theorem transverse_mirror (z : ℍ) : transverse (mirror z) = -transverse z := by
  rw [transverse, transverse, mirror_modulusSq, R2EOctagonBelyiSide.SectorReflection.mirror_re]
  ring

/-- The marked oblique reflection is the same map as the planar column exchange. -/
theorem klein_reflectedOblique (z : ℍ) :
    coordinates (mirror (reflectedOblique z)) = swapXY (coordinates (mirror z)) := by
  let w := reflectedOblique z
  let a := axisRatio (mirror z)
  let b := transverse (mirror z)
  let s : ℝ := Real.sqrt 2 / 2
  have hs : s ^ 2 = 1 / 2 := by
    dsimp only [s]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hs' : s = (Real.sqrt 2)⁻¹ := by
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hn := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    dsimp only [s]
    field_simp [hn]
    nlinarith only [h]
  have hx : axisRatio w = s * (a + b) := by
    change axisRatio ((r : ℍ ≃ᵢ ℍ) (mirror z)) = _
    rw [axisRatio_r]
    unfold a b s axisRatio transverse
    ring
  have hi : (↑(r⁻¹) : ℍ ≃ᵢ ℍ) w = mirror z :=
    inv_smul_smul r (mirror z)
  have he := axisRatio_r_inv w
  rw [hi] at he
  have he' : a = s * (axisRatio w - transverse w) := by
    change axisRatio (mirror z) = _
    rw [he]
    unfold s axisRatio transverse
    ring
  have hy : -transverse w = s * (a - b) := by
    have h : -transverse w = 2 * s * a - axisRatio w := by
      linear_combination -(2 * s) * he' -
        2 * (axisRatio w - transverse w) * hs
    rw [h, hx]
    ring
  change coordinates (mirror w) = swapXY (coordinates (mirror z))
  rw [coordinates_pair, coordinates_pair, axis_mirror, transverse_mirror, hx, hy]
  change (s * (a + b), s * (a - b)) = swapXY (a, b)
  rw [hs']
  unfold swapXY
  apply Prod.ext <;> dsimp only <;> ring

end Bolza.KYBall.OctagonMarkedOblique

#print axioms Bolza.KYBall.OctagonMarkedOblique.coordinates_reflectedOblique
#print axioms Bolza.KYBall.OctagonMarkedOblique.klein_reflectedOblique
