/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistIndexedSignedLift
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistDeckGraphLocality
public import Bolza.TorusTwoHoledCutClosedLeaf
import Bolza.ThinPartNativeMinimum
import Bolza.PaperSkeleton.ClosedGeodesicsLoops

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistIndexedDevelopedGraph

open Set Topology Metric Model Geodesics ClosedGeodesicsLoops
open CutTopologyCellRegions CutTopologyPolygonInteriorDomain CutMeshExistDeckGraphLocality
open CutMeshEqualityPantsNativeRefinement
open CutMeshExistIndexedSignedLift
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedRefinement
open TorusTwoHoledCutClosedPolygon TorusTwoHoledCutClosedLeaf TorusTwoHoledCutCompressionFormula
open TorusTwoHoledCutPolygonSigns (Polygon)
open TorusTwoHoledCutSignedExtension (radius extendSigned_agrees)
open ThinPartTriangleSquare ThinPartNativeHalfspaces ThinPartNativeDirichlet ThinPartNativeMinimum
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {o : ℍ} {A : Collars c}
variable {P : MarkedClipping c o} {d : ℕ} {F : Compression A}

/-- Read the actual closed leaf map in native, rather than simplex,
coordinates. All leaves in one polygon use the same closed map. -/
def indexedLeafMap (G : ∀ R : regions P.axes o, ClosedPolygon F P R)
    (q : RefinedFace P d) (w : q.2.val.region) : X.carrier :=
  (G q.1.1).map (polygonPoint q ((leafChart q).symm w))

theorem indexedLeafMap_continuous (G : ∀ R : regions P.axes o, ClosedPolygon F P R)
    (q : RefinedFace P d) : Continuous (indexedLeafMap G q) := by
  have h : Continuous (fun w : q.2.val.region => polygonPoint q ((leafChart q).symm w)) := by
    change Continuous (fun w : q.2.val.region =>
      (⟨coordinates ((leafChart q) ((leafChart q).symm w)).val,
        leafCoordinates_mem q ((leafChart q) ((leafChart q).symm w)).property⟩ : Polygon P q.1.1))
    exact (coordinates_continuous.comp (continuous_subtypeVal.comp
      ((leafChart q).continuous.comp (leafChart q).symm.continuous))).subtype_mk _
  exact (G q.1.1).map.continuous.comp h

def indexedGraph (G : ∀ R : regions P.axes o, ClosedPolygon F P R)
    (q : RefinedFace P d) (g : X.group) : Set (ℍ × X.carrier) :=
  developedGraph q.2.val.region (indexedLeafMap G q) g

theorem indexedLeaf_in_cell (P : MarkedClipping c o) (q : RefinedFace P d) :
    q.2.val.region ⊆ cell X.group o :=
  (subset_iUnion (fun q : RefinedFace P d => q.2.val.region) q).trans (refined_triangles_cover_cell P d).le

/-- The compressed value at a native off-cuff point is read on a
developed closed leaf. -/
theorem exists_indexedGraph_at_compressed (P : MarkedClipping c o) (d : ℕ)
    (G : ∀ R : regions P.axes o, ClosedPolygon F P R)
    (u : ℍ) (hu : X.projection u ∈ TorusTwoHoledCutIndexedBands.clearAt A 0) :
    ∃ (q : RefinedFace P d) (g : X.group), (u, (F.map ⟨X.projection u, hu⟩).val) ∈ indexedGraph G q g := by
  obtain ⟨g, w, hw, he⟩ := translates_cover X.group X.disjoint o u
  obtain ⟨q, hq⟩ := mem_iUnion.mp ((refined_triangles_cover_cell P d).symm.le hw)
  let t : q.2.val.region := ⟨w, hq⟩
  let p := polygonPoint q ((leafChart q).symm t)
  have hpr : polygonProjection p = X.projection w := by
    change polygonProjection (polygonPoint q ((leafChart q).symm t)) = X.projection t.val
    rw [project_polygonPoint, (leafChart q).apply_symm_apply]
  have hpu : polygonProjection p = X.projection u :=
    hpr.trans ((projection_invariant X g w).symm.trans (congrArg X.projection he))
  have hp : polygonProjection p ∈ TorusTwoHoledCutIndexedBands.clearAt A 0 := hpu.symm ▸ hu
  have hchart : indexedLeafMap G q t = (F.map ⟨X.projection u, hu⟩).val := by
    change (G q.1.1).map p = _
    exact ((G q.1.1).offCuff p hp).trans
      (congrArg (fun x : TorusTwoHoledCutIndexedBands.clearAt A 0 => (F.map x).val) (Subtype.ext hpu))
  exact ⟨q, g, t, Prod.ext he hchart⟩

/-- The chart value at a strict signed lift is read on an actual
developed closed leaf. -/
theorem exists_indexedGraph_at_strict (P : MarkedClipping c o) (d : ℕ)
    (G : ∀ R : regions P.axes o, ClosedPolygon F P R)
    (b : Fin n × Bool) (u : indexedSignedDomain A b)
    (hu : 0 < CutTopologyHalfPatches.signedValue b.2 (radius A b.1 (indexedTubePoint A b u))) :
    ∃ (q : RefinedFace P d) (g : X.group), (u.val, indexedSignedChart A b u) ∈ indexedGraph G q g := by
  have h := indexed_strict_signed_offCuff A b u hu
  have he : (F.map ⟨X.projection u.val, h⟩).val = indexedSignedChart A b u :=
    extendSigned_agrees F b.1 b.2 (indexedTubePoint A b u) h hu.le
  rw [← he]
  exact exists_indexedGraph_at_compressed P d G u.val h

end Bolza.PaperSkeleton.BersDraft.CutMeshExistIndexedDevelopedGraph
