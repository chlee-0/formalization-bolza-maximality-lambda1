/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedTrialFaceChart
import Bolza.KYBall.NativeMarkedTrialOpenLoad
import Bolza.KYBall.OctagonTrialFaceLoads

/-! The literal load and closed trial on adjacent tiles in a shared native chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeMarkedWallBranchReadout

open GluedCurve Set Topology
open scoped UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open ThinPartFermi (Plane)
open ThinPartCoordinateChambers (V motion)
open NativeChamberLabels (mul)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2EOctagonBelyiSide.SectorReflection (mirror)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open NativeMarkedTrialTessellation (TileIndex tileIsometry)
open NativeMarkedTrialSideRigidity (Face faceReflection)
open NativeMarkedTrialC1 (trial tileLabel tileLabel_action)
open NativeMarkedTrialFaceChart (tileChartIsometry tileChart_point tileChart_reference tileChart_neighbor)
open NativeMarkedTrialOverlapJets (reflectedCoordinates planeReflection faceLabel)
open NativeKleinMetric (upperPoint)
open NativeKleinPatch (disk upperPoint_coordinates)
open OctagonTriangleInteriors (reflectedRegion)
open OctagonTriangleReadout (openSeed)
open OctagonTrialFold (extend)
open OctagonMarkedInterior (point)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open OctagonTrialFaceJets (columns)

local notation "C₀" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0
local notation "coord" => SphereGeneratorAction.coordinates

variable (G : Geometry) {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
variable (hc : CenterMark F) (hm : MidpointMark F)

/-- Read the closed trial at every point of the stated tile, including its seams. -/
theorem closed_trial_in_chart (n : Fin 3) {i j : TileIndex} {p : Plane}
    (hp : tileIsometry i (mirror (upperPoint p)) ∈ tileIsometry j '' closure reflectedRegion) :
    trial G F hc hm n (NativeKleinMetric.point G (tileChartIsometry G F i) p) =
      motion (tileLabel G F hc hm j)
        (columns (reflectedCoordinates ((tileIsometry j).symm
          (tileIsometry i (mirror (upperPoint p)))))) n := by
  rw [tileChart_point]
  obtain ⟨z, hz, h⟩ := hp
  rw [← h, (tileIsometry j).symm_apply_apply]
  change extend (NativeMarkedClosedChamber.closedSeed G F hc hm)
      (coord (point G F (tileIsometry j z))) n = _
  rw [tileLabel_action G F hc hm]
  exact congrFun (NativeMarkedTrialClosedFold.folded_at_motion G F hc hm
    ⟨z, hz⟩ (tileLabel G F hc hm j)) n

/-- The open seed is read on the same native chart as the closed trial. -/
theorem open_fold_in_chart (e : ℍ ≃ᵢ ℍ)
    (he : ∀ z, coord (point G F (e z)) = coord (point G F z))
    (H : reflectedRegion ≃ₜ (C₀).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z))
    (f : Plane → V) {i j : TileIndex} {p : Plane}
    (hp : tileIsometry i (mirror (upperPoint p)) ∈ tileIsometry j '' reflectedRegion) :
    extend (openSeed H f) (coord (NativeKleinMetric.point G (tileChartIsometry G F i) p)) =
      motion (tileLabel G F hc hm j)
        (f (reflectedCoordinates ((tileIsometry j).symm
          (tileIsometry i (mirror (upperPoint p)))))) := by
  rw [tileChart_point]
  let z := tileIsometry i (mirror (upperPoint p))
  have hz : KleinOctagonMirrors.coordinates z ∈ NativeMarkedTrialKleinCover.kleinOpenTile j :=
    ⟨z, hp, rfl⟩
  have h := NativeMarkedTrialOpenLoad.fold_on_open_tile G F hc hm e he H hH f j
    (tileLabel G F hc hm j) (tileLabel_action G F hc hm j) hz
  rw [upperPoint_coordinates] at h
  exact h

/-- On the adjacent open half the folded load is the classical Klein
Laplacian of the reflected branch, with the transported crossing label. -/
theorem neighbor_load (e : ℍ ≃ᵢ ℍ)
    (he : ∀ z, coord (point G F (e z)) = coord (point G F z))
    (H : reflectedRegion ≃ₜ (C₀).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z))
    {i j : TileIndex} {face : Face} (hrel : (tileIsometry i)⁻¹ * tileIsometry j = faceReflection face)
    {p : Plane} (hd : p ∈ disk)
    (hp : tileIsometry i (mirror (upperPoint p)) ∈ tileIsometry j '' reflectedRegion)
    (n : Fin 3) :
    extend (openSeed H OctagonTrialFaceLoads.load)
      (coord (NativeKleinMetric.point G (tileChartIsometry G F i) p)) n =
      KleinTrialLaplacian.laplacian (fun q =>
        motion (mul (tileLabel G F hc hm i) (faceLabel face)) (columns (planeReflection face q)) n) p := by
  have h := congrFun (open_fold_in_chart G F hc hm e he H hH OctagonTrialFaceLoads.load hp) n
  rw [h]
  obtain ⟨hq, hl⟩ := tileChart_neighbor G F hc hm hrel hd
  rw [hq, hl]
  cases face with
  | axis => exact (OctagonTrialFaceLoads.laplacian_axis_motion hd _ n).symm
  | circular => exact (OctagonTrialFaceLoads.laplacian_circle_motion hd _ n).symm
  | oblique => exact (OctagonTrialFaceLoads.laplacian_oblique_motion hd _ n).symm

end Bolza.KYBall.NativeMarkedWallBranchReadout

#print axioms Bolza.KYBall.NativeMarkedWallBranchReadout.closed_trial_in_chart
#print axioms Bolza.KYBall.NativeMarkedWallBranchReadout.open_fold_in_chart
#print axioms Bolza.KYBall.NativeMarkedWallBranchReadout.neighbor_load
