/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedTrialOverlapJets
import Bolza.KYBall.NativeMarkedTrialC1

/-! Read adjacent branches in the native chart of the reference tile. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeMarkedTrialFaceChart

open GluedCurve Set
open scoped UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open ThinPartFermi (Plane)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2EOctagonBelyiSide.SectorReflection (mirror mirror_mirror)
open R2FMetricTransport.Base (BiholomorphicComparison)
open OctagonMarkedDeveloping (comparisonIsometry)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open NativeMarkedTrialTessellation (TileIndex tileIsometry)
open NativeMarkedTrialSideRigidity (Face faceReflection)
open NativeMarkedTrialOverlapJets (planeReflection faceLabel reflectedCoordinates
  reflectedCoordinates_face face_transition)
open NativeMarkedTrialC1 (tileLabel tileLabel_action)
open NativeKleinMetric (upperPoint coordinates_upperPoint)
open NativeKleinPatch (disk)
open NativeChamberLabels (mul)

private theorem reflection_eq_mirror (z : ℍ) : ThinPartCayleySchwarz.reflection z = mirror z := by
  apply UpperHalfPlane.ext
  change ((UpperHalfPlane.J • z : ℍ) : ℂ) = (mirror z : ℂ)
  rw [UpperHalfPlane.coe_J_smul]
  apply Complex.ext <;> simp [mirror]

variable (G : Geometry) {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))

/-- Use the native metric in the reflected reference coordinates of tile i. -/
def tileChartIsometry (i : TileIndex) : ℍ ≃ᵢ ℍ :=
  ThinPartCayleySchwarz.reflection.trans ((tileIsometry i).trans (comparisonIsometry G F))

theorem tileChart_point (i : TileIndex) (p : Plane) :
    NativeKleinMetric.point G (tileChartIsometry G F i) p =
      OctagonMarkedInterior.point G F (tileIsometry i (mirror (upperPoint p))) := by
  change G.projection (comparisonIsometry G F
      (tileIsometry i (ThinPartCayleySchwarz.reflection (upperPoint p)))) = _
  rw [reflection_eq_mirror]
  rfl

theorem tileChart_reference {p : Plane} (hp : p ∈ disk) :
    reflectedCoordinates (mirror (upperPoint p)) = p := by
  unfold reflectedCoordinates
  rw [mirror_mirror, coordinates_upperPoint hp]

/-- In the chart of tile i the neighboring tile reads by the literal
reference reflection, with the corresponding signed label. -/
theorem tileChart_neighbor (hc : CenterMark F) (hm : MidpointMark F)
    {i j : TileIndex} {face : Face}
    (hrel : (tileIsometry i)⁻¹ * tileIsometry j = faceReflection face)
    {p : Plane} (hp : p ∈ disk) :
    reflectedCoordinates ((tileIsometry j).symm (tileIsometry i (mirror (upperPoint p)))) =
      planeReflection face p ∧
    tileLabel G F hc hm j = mul (tileLabel G F hc hm i) (faceLabel face) := by
  obtain ⟨hback, hl⟩ := face_transition G F hc hm hrel
    (tileLabel_action G F hc hm i) (tileLabel_action G F hc hm j)
  refine ⟨?_, hl⟩
  rw [hback, (tileIsometry i).symm_apply_apply, reflectedCoordinates_face, tileChart_reference hp]

end Bolza.KYBall.NativeMarkedTrialFaceChart

#print axioms Bolza.KYBall.NativeMarkedTrialFaceChart.tileChart_point
#print axioms Bolza.KYBall.NativeMarkedTrialFaceChart.tileChart_reference
#print axioms Bolza.KYBall.NativeMarkedTrialFaceChart.tileChart_neighbor
