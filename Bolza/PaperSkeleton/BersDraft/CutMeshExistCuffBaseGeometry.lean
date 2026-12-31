/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistCuffCarrier
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistBaseFrontier
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistTriangleGerm
import Bolza.PaperSkeleton.BersDraft.CutMeshExistBaseRegions
import Bolza.PaperSkeleton.BersDraft.CutMeshExistBaseRegular
import Bolza.PaperSkeleton.BersDraft.CutTopologyFrontierSpokeSupport
import Bolza.ThinPartJunctionCorners
import Bolza.ThinPartTriangleDirections

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistCuffBaseGeometry

open Set Filter Topology Model Geodesics
open CutMeshClosedFan CutMeshExistBaseFrontier CutMeshExistBaseRegions CutMeshExistBaseRegular
open CutMeshExistCuffCarrier CutMeshExistSlotHalves CutMeshExistSlotHeight CutMeshExistTriangleGerm
open CutMeshFanBases CutMeshFanCoverage CutMeshPolygonMarks CutMeshTriangleBoundary CutMeshTriangleCoordinates
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyDirichletCuffs CutTopologyDirichletChambers
open CutTopologyDirichletLines CutTopologyFrontierSpokeSupport
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines
open ThinPartFermi (Plane)
open ThinPartFanMeasure ThinPartFanTriangles ThinPartNativeDirichlet ThinPartNativeHalfspaces
open ThinPartTriangleSquare
open ThinPartJunctionCorners (triangle_cyclic)
open ThinPartTriangleDirections (determinant_cyclic)
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

def baseHeight (P : MarkedPolygonFamily A D x) (q : FanFace P) (w : ℍ) : ℝ :=
  edgeHeight (baseLeft q.2) (baseRight q.2) (coordinates w)

def baseInward (P : MarkedPolygonFamily A D x) (q : FanFace P) : Bool :=
  triangleSide (baseLeft q.2) (baseRight q.2) (P.center q.1).val

private theorem base_determinant_ne (P : MarkedPolygonFamily A D x) (q : FanFace P) :
    determinant (baseLeft q.2) (baseRight q.2) (P.center q.1).val ≠ 0 := by
  rw [determinant_cyclic]
  exact fanTriangle_determinant_ne P q.1 q.2

theorem base_interior_iff_strictHalf_near (P : MarkedPolygonFamily A D x) (q : FanFace P)
    {w : ℍ} (hw : w ∈ openSpoke (baseLeft q.2) (baseRight q.2)) :
    ∀ᶠ z in 𝓝 w, z ∈ interior (faceDomain P q) ↔ z ∈ strictHalf (baseHeight P q) (baseInward P q) := by
  unfold faceDomain
  rw [triangle_cyclic]
  exact (triangle_germ_at_openSpoke (base_determinant_ne P q) hw).mono fun _ h => h.2

theorem baseHeight_continuous (P : MarkedPolygonFamily A D x) (q : FanFace P) :
    Continuous (baseHeight P q) := by
  unfold baseHeight edgeHeight
  exact (continuous_const.mul (coordinates_continuous.snd.sub continuous_const)).sub
    (continuous_const.mul (coordinates_continuous.fst.sub continuous_const))

private theorem exists_cellWall_of_cuff (P : MarkedPolygonFamily A D x) (q : FanFace P)
    {w : ℍ} (hw : w ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (hc : X.projection w ∈ ⋃ i, range (c i).path) : ∃ L : CellWall A x, w ∈ (wall L).carrier := by
  have h : w ∈ cell X.group x ∩ (X.projection ⁻¹' ⋃ i, range (c i).path) :=
    ⟨openBase_mem_cell P q hw, hc⟩
  rw [intersect_cuff_preimage A] at h
  obtain ⟨L, hL⟩ := mem_iUnion.mp h.2
  exact ⟨L, (meetingLine_carrier L).symm ▸ hL⟩

private theorem base_endpoints_mem_wall (P : MarkedPolygonFamily A D x) (q : FanFace P)
    {w : ℍ} (hw : w ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (L : CellWall A x) (hL : w ∈ (wall L).carrier) :
    baseLeft q.2 ∈ (wall L).carrier ∧ baseRight q.2 ∈ (wall L).carrier := by
  have hF (p : ℍ) (hp : p ∈ spoke (baseLeft q.2) (baseRight q.2)) :
      coordinates p ∈ frontier (CutTopologyPolygonBoundary.weakRegion A x (P.center q.1).val) := by
    rw [P.region_eq q.1]
    exact (base_spec q.2).2.2.2.2.1 ((spoke_mem_iff _ _ _).mp hp)
  have hM := frontier_spoke_subset_cuff_of_open_contact (P.center q.1).property.1 hF hw L hL
  exact ⟨hM ((spoke_mem_iff _ _ _).mpr (left_mem_segment ℝ _ _)),
    hM ((spoke_mem_iff _ _ _).mpr (right_mem_segment ℝ _ _))⟩

private theorem baseHeight_eq_zero_iff_wall (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (L : CellWall A x) (hl : baseLeft q.2 ∈ (wall L).carrier) (hr : baseRight q.2 ∈ (wall L).carrier)
    (z : ℍ) : baseHeight P q z = 0 ↔ z ∈ (wall L).carrier := by
  let p := baseLeft q.2
  let r := baseRight q.2
  let v := (P.center q.1).val
  let t := faceWeights p r v (coordinates z)
  have hp : affineScore (wall L) (coordinates p) = 0 := (carrier_iff_equation (wall L) p).mp hl
  have hq : affineScore (wall L) (coordinates r) = 0 := (carrier_iff_equation (wall L) r).mp hr
  have hv : affineScore (wall L) (coordinates v) ≠ 0 :=
    wall_score_ne_zero_of_offCuffs (P.center q.1).property.1 L
  have hd : determinant p r v ≠ 0 := base_determinant_ne P q
  have hs : affineScore (wall L) (coordinates z) = t.2 * affineScore (wall L) (coordinates v) := by
    calc
      _ = affineScore (wall L) (faceAffine p r v t) :=
        congrArg (affineScore (wall L)) (faceAffine_weights p r v hd (coordinates z)).symm
      _ = _ := by rw [faceAffine, score_affine_three, hp, hq]; simp
  have ht : t.2 = baseHeight P q z / determinant p r v := rfl
  have hwall : z ∈ (wall L).carrier ↔ affineScore (wall L) (coordinates z) = 0 :=
    carrier_iff_equation (wall L) z
  refine Iff.trans ?_ hwall.symm
  rw [hs, mul_eq_zero, or_iff_left hv, ht, div_eq_iff hd, zero_mul]

/-- At an open cuff base, the nearby native cuff is exactly the
zero set of the oriented base height. This holds on either Dirichlet lift. -/
theorem base_projection_mem_cuffs_iff_height_zero_near (P : MarkedPolygonFamily A D x) (q : FanFace P)
    {w : ℍ} (hw : w ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (hc : X.projection w ∈ ⋃ i, range (c i).path) :
    ∀ᶠ z in 𝓝 w, X.projection z ∈ (⋃ i, range (c i).path) ↔ baseHeight P q z = 0 := by
  obtain ⟨L, hL⟩ := exists_cellWall_of_cuff P q hw hc
  obtain ⟨hl, hr⟩ := base_endpoints_mem_wall P q hw L hL
  exact (projection_mem_cuffs_iff_wall_near D L hL).mono
    fun z hz => hz.trans (baseHeight_eq_zero_iff_wall P q L hl hr z).symm

end Bolza.PaperSkeleton.BersDraft.CutMeshExistCuffBaseGeometry
