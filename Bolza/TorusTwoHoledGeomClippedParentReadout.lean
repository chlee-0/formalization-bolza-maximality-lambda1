/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledGeomClippedFaceSelection
public import Bolza.TorusTwoHoledCutPolygonFibres
public import Bolza.TorusTwoHoledCutIndexedBands
import Bolza.TorusTwoHoledGeomClippedBaseInteriors
import Bolza.PaperSkeleton.BersDraft.CutTopologyPolygonInteriorDomain
import Bolza.ThinPartCellGluing

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomClippedParentReadout

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinement
open PaperSkeleton.BersDraft.CutTopologyPolygonInteriorDomain
open PaperSkeleton.BersDraft.CutTopologyPolygonBoundary (weakRegion)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutCompatibleCore
open TorusTwoHoledCutIndexedBands TorusTwoHoledCutBankCoordinates TorusTwoHoledCutClosedPolygon
open TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedTriangles TorusTwoHoledCutClippedRefinement
open TorusTwoHoledCutClosedLeaf TorusTwoHoledCutPolygonSigns TorusTwoHoledCutPolygonFibres
open TorusTwoHoledGeomClippedFaceSelection TorusTwoHoledGeomClippedBaseInteriors
open ThinPartNativeHalfspaces ThinPartCellGluing ThinPartNativeDirichlet ThinPartEmbeddedCollar
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {C : CompatibleCore A} {M : MarkedClipping c o} {d : ℕ}

theorem clipped_parent_subset_cell (q : Face M) :
    (nativeTriangle M q).region ⊆ cell X.group o := by
  rw [← triangles_cover_cell M]
  exact subset_iUnion (fun r => (nativeTriangle M r).region) q

def leafInParent (q : RefinedFace M d) (u : q.2.val.region) :
    (nativeTriangle M q.1).region :=
  ⟨u.val, NativeTriangle.descendant_region_subset q.2.property u.property⟩

private def pointInPolygon (q : Face M) (u : (nativeTriangle M q).region) : Polygon M q.1 := by
  refine ⟨coordinates u.val, ?_⟩
  change coordinates u.val ∈ weakRegion M.axes o (M.center q.1).val
  rw [M.region_eq q.1]
  exact triangle_subset_region M q u.property

/-- Read the lifted face using the chosen signed extension on its parent
polygon. Its leaf maps use the same readout, including at a cuff. -/
@[no_expose] def parentCutPoint (S : ClippedFaceSelection C M d) (q : Face M)
    (u : (nativeTriangle M q).region) : X.carrier :=
  (S.polygon q.1).map (pointInPolygon q u)

theorem side_leaf_map_val (S : ClippedFaceSelection C M d) (k : Fin C.core.count)
    (q : SideLeaf S k) (t : FaceDomain) :
    (sideLeafMap S k q t).val = parentCutPoint S q.val.1 (leafInParent q.val (leafChart q.val t)) := by
  unfold parentCutPoint
  rfl

private theorem polygon_projection_at (q : Face M) (u : (nativeTriangle M q).region) :
    polygonProjection (pointInPolygon q u) = X.projection u.val :=
  congrArg X.projection (coordinates_injective (coordinates_polygonLift (pointInPolygon q u)))

theorem projected_parent_contact (S : ClippedFaceSelection C M d) {q r : Face M}
    {u : (nativeTriangle M q).region} {v : (nativeTriangle M r).region}
    (h : parentCutPoint S q u = parentCutPoint S r v) :
    X.projection u.val = X.projection v.val := by
  unfold parentCutPoint at h
  have he := polygonProjection_eq_of_closed_eq (S.polygon q.1) (S.polygon r.1)
    (pointInPolygon q u) (pointInPolygon r v) h
  rwa [polygon_projection_at q u, polygon_projection_at r v] at he

theorem parent_cut_eq_of_same_polygon (S : ClippedFaceSelection C M d) {q r : Face M}
    (hreg : q.1 = r.1) (u : (nativeTriangle M q).region) (v : (nativeTriangle M r).region)
    (h : u.val = v.val) : parentCutPoint S q u = parentCutPoint S r v := by
  rcases q with ⟨Q, i⟩
  rcases r with ⟨R, j⟩
  change Q = R at hreg
  subst R
  unfold parentCutPoint
  exact congrArg (S.polygon Q).map (Subtype.ext (congrArg coordinates h))

theorem parent_cut_continuous (S : ClippedFaceSelection C M d) (q : Face M) :
    Continuous (parentCutPoint S q) := by
  unfold parentCutPoint
  exact (S.polygon q.1).map.continuous.comp
    ((coordinates_continuous.comp continuous_subtypeVal).subtype_mk _)

theorem parent_cut_eq_off_cuffs (S : ClippedFaceSelection C M d) {q r : Face M}
    (u : (nativeTriangle M q).region) (v : (nativeTriangle M r).region)
    (hu : X.projection u.val ∈ clearAt A 0) (hv : X.projection v.val ∈ clearAt A 0)
    (h : X.projection u.val = X.projection v.val) : parentCutPoint S q u = parentCutPoint S r v := by
  unfold parentCutPoint
  have hup : polygonProjection (pointInPolygon q u) ∈ clearAt A 0 := by rwa [polygon_projection_at]
  have hvp : polygonProjection (pointInPolygon r v) ∈ clearAt A 0 := by rwa [polygon_projection_at]
  apply (closed_polygon_eq_iff_off_cuff (S.polygon q.1) (S.polygon r.1) _ _ hup hvp).mpr
  simpa only [polygon_projection_at] using h

theorem parent_cut_cuff_coordinates (S : ClippedFaceSelection C M d) {q : Face M}
    (u : (nativeTriangle M q).region) (i : Fin n) (h : X.projection u.val ∈ range (c i).path) :
    ∃ (b : Bool) (θ : UnitAddCircle),
      X.projection u.val = cuffPoint A i θ ∧ parentCutPoint S q u = bankPoint A (i, b) θ := by
  have hp : polygonProjection (pointInPolygon q u) ∈ range (c i).path := by rwa [polygon_projection_at]
  obtain ⟨b, θ, hθ, hbank⟩ := polygon_cuff_coordinates (S.polygon q.1) (pointInPolygon q u) i hp
  exact ⟨b, θ, (polygon_projection_at q u).symm.trans hθ, hbank⟩

private theorem clipped_parent_interior_contact_left (S : ClippedFaceSelection C M d) {q r : Face M}
    {u : (nativeTriangle M q).region} {v : (nativeTriangle M r).region}
    (hu : u.val ∈ interior (nativeTriangle M q).region)
    (h : parentCutPoint S q u = parentCutPoint S r v) : q = r ∧ u.val = v.val := by
  have hp := projected_parent_contact S h
  have hq : u.val ∈ interior (cell X.group o) := interior_mono (clipped_parent_subset_cell q) hu
  have hr := clipped_parent_subset_cell r v.property
  have ha := X.quotient.injective ((X.projection_eq u.val).trans (hp.trans (X.projection_eq v.val).symm))
  have huv := (interior_fiber_unique X.group X.disjoint o u.val v.val hq hr ha).symm
  exact ⟨clipped_face_eq_of_interior_contact M hu (huv.symm ▸ v.property), huv⟩

/-- A contact touching either open parent triangle has a single
uncompressed representative in a single parent. -/
theorem clipped_parent_interior_contact (S : ClippedFaceSelection C M d) {q r : Face M}
    {u : (nativeTriangle M q).region} {v : (nativeTriangle M r).region}
    (hi : u.val ∈ interior (nativeTriangle M q).region ∨ v.val ∈ interior (nativeTriangle M r).region)
    (h : parentCutPoint S q u = parentCutPoint S r v) : q = r ∧ u.val = v.val := by
  rcases hi with hu | hv
  · exact clipped_parent_interior_contact_left S hu h
  · obtain ⟨hface, hpoint⟩ := clipped_parent_interior_contact_left S hv h.symm
    exact ⟨hface.symm, hpoint.symm⟩

end Bolza.TorusTwoHoledGeomClippedParentReadout
