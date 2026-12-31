/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutClosedPolygon
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistNativeSimplex
public import Bolza.TorusTwoHoledCutNativeFanCoverage
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativePatchTrace
import Bolza.ThinPartCellRadial

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutClosedLeaf

open Set Topology MeasureTheory PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft
open CutMeshCellRealization CutMeshExistNativeSimplex CutMeshEqualityPantsNativeRefinement
open CutMeshEqualityPantsNativePatchTrace CutTopologyTriangleProjection CutTopologyPolygonInteriorDomain
open CutTopologyPolygonBoundary (weakRegion)
open ThinPartNativeHalfspaces ThinPartCellRadial
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedTriangles
open TorusTwoHoledCutIndexedBands (clearAt)
open TorusTwoHoledCutClippedRefinement TorusTwoHoledCutPolygonSigns TorusTwoHoledCutClippedSidePatches
open TorusTwoHoledCutCompatibleCore TorusTwoHoledCutClosedPolygon TorusTwoHoledCutNativeFanCoverage
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {P : MarkedClipping c o} {d : ℕ}

def leafChart (q : RefinedFace P d) : FaceDomain ≃ₜ q.2.val.region :=
  nativeSimplexChart q.2.val.x q.2.val.y q.2.val.z
    (NativeTriangle.descendant_det_ne (triangle_nondegenerate P q.1) q.2.property)

theorem leafChart_interior (q : RefinedFace P d) (t : FaceDomain) :
    (leafChart q t).val ∈ interior q.2.val.region ↔ t ∈ positiveWeights :=
  nativeSimplexChart_interior _ _ _
    (NativeTriangle.descendant_det_ne (triangle_nondegenerate P q.1) q.2.property) t

theorem leafCoordinates_mem (q : RefinedFace P d) {u : ℍ} (hu : u ∈ q.2.val.region) :
    coordinates u ∈ Polygon P q.1.1 := by
  change coordinates u ∈ weakRegion P.axes o (P.center q.1.1).val
  rw [P.region_eq q.1.1]
  exact triangle_subset_region P q.1 (NativeTriangle.descendant_region_subset q.2.property hu)

private theorem leafCoordinates_interior (q : RefinedFace P d) {u : ℍ}
    (hu : u ∈ interior q.2.val.region) : coordinates u ∈ interior (Polygon P q.1.1) := by
  apply mem_interior_iff_mem_nhds.mpr
  have ho := coordinates_openMap _ (isOpen_interior : IsOpen (interior q.2.val.region))
  exact Filter.mem_of_superset (ho.mem_nhds (mem_image_of_mem coordinates hu))
    (image_subset_iff.mpr (interior_subset.trans (fun _ h => leafCoordinates_mem q h)))

def polygonPoint (q : RefinedFace P d) (t : FaceDomain) : Polygon P q.1.1 :=
  ⟨coordinates (leafChart q t).val, leafCoordinates_mem q (leafChart q t).property⟩

theorem project_polygonPoint (q : RefinedFace P d) (t : FaceDomain) :
    polygonProjection (polygonPoint q t) = X.projection (leafChart q t).val :=
  congrArg X.projection (coordinates_injective (coordinates_polygonLift (polygonPoint q t)))

def simplexMap (C : CompatibleCore A) (q : RefinedFace P d)
    (G : ClosedPolygon C.compression P q.1.1) (k : Fin C.core.count)
    (hside : ∀ u : ℍ, coordinates u ∈ interior q.1.1.val → X.projection u ∈ C.core.side k) :
    C(FaceDomain, C.core.piece k) :=
  ⟨fun t => ⟨G.map (polygonPoint q t), closed_polygon_in_piece C G k hside _⟩,
    (G.map.continuous.comp ((coordinates_continuous.comp
      (continuous_subtypeVal.comp (leafChart q).continuous)).subtype_mk _)).subtype_mk _⟩

theorem simplexMap_open_formula (C : CompatibleCore A) (q : RefinedFace P d)
    (G : ClosedPolygon C.compression P q.1.1) (k : Fin C.core.count)
    (hside : ∀ u : ℍ, coordinates u ∈ interior q.1.1.val → X.projection u ∈ C.core.side k)
    (t : FaceDomain) (ht : t ∈ positiveWeights) :
    ∃ h : X.projection (leafChart q t).val ∈ C.core.side k,
      (simplexMap C q G k hside t).val = (C.core.compress k ⟨X.projection (leafChart q t).val, h⟩).val := by
  let p := polygonPoint q t
  have hi : p ∈ interiorDomain P.axes o (P.center q.1.1).val :=
    leafCoordinates_interior q ((leafChart_interior q t).mpr ht)
  have hs : polygonProjection p ∈ C.core.side k := by
    apply hside (polygonLift p)
    rw [coordinates_polygonLift p, ← P.region_eq q.1.1]
    exact hi
  have hc : polygonProjection p ∈ clearAt A 0 := interior_off_cuff (A := A) P q.1.1 ⟨p, hi⟩
  have hproj : polygonProjection p = X.projection (leafChart q t).val := project_polygonPoint q t
  have hs' : X.projection (leafChart q t).val ∈ C.core.side k := by rwa [← hproj]
  refine ⟨hs', ?_⟩
  change G.map p = _
  calc
    G.map p = (C.compression.map ⟨polygonProjection p, hc⟩).val := G.offCuff p hc
    _ = (C.core.compress k ⟨polygonProjection p, hs⟩).val :=
      (C.restriction k ⟨polygonProjection p, hs⟩ hc).symm
    _ = _ := congrArg (fun x : C.core.side k => (C.core.compress k x).val) (Subtype.ext hproj)

/-- The literal positive simplex image has precisely the projected open
native triangle as its trace on the original side. -/
theorem simplexMap_open_trace (C : CompatibleCore A) (q : RefinedFace P d)
    (G : ClosedPolygon C.compression P q.1.1) (k : Fin C.core.count)
    (hside : ∀ u : ℍ, coordinates u ∈ interior q.1.1.val → X.projection u ∈ C.core.side k) :
    pullToSide C.core k (simplexMap C q G k hside '' positiveWeights) =
      X.projection '' interior q.2.val.region := by
  ext x
  constructor
  · rintro ⟨hx, y, ⟨t, ht, rfl⟩, hy⟩
    obtain ⟨hs, he⟩ := simplexMap_open_formula C q G k hside t ht
    have h := (C.core.compress k).injective (Subtype.ext (he.symm.trans hy))
    exact ⟨(leafChart q t).val, (leafChart_interior q t).mpr ht, congrArg Subtype.val h⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨t, ht⟩ := (leafChart q).surjective ⟨u, interior_subset hu⟩
    have htu : (leafChart q t).val = u := congrArg Subtype.val ht
    have hpos : t ∈ positiveWeights := (leafChart_interior q t).mp (by rwa [htu])
    obtain ⟨hs, he⟩ := simplexMap_open_formula C q G k hside t hpos
    have hs' : X.projection u ∈ C.core.side k := (congrArg X.projection htu) ▸ hs
    refine ⟨hs', simplexMap C q G k hside t, ⟨t, hpos, rfl⟩, he.trans ?_⟩
    exact congrArg (fun y : C.core.side k => (C.core.compress k y).val)
      (Subtype.ext (congrArg X.projection htu))

theorem simplexMap_patch_trace (C : CompatibleCore A) (q : RefinedFace P d)
    (G : ClosedPolygon C.compression P q.1.1) (k : Fin C.core.count)
    (hside : ∀ u : ℍ, coordinates u ∈ interior q.1.1.val → X.projection u ∈ C.core.side k)
    (patch : TrianglePatch X) (hx : patch.x = q.2.val.x) (hy : patch.p = q.2.val.y) (hz : patch.q = q.2.val.z) :
    patch.face =ᵐ[PaperSkeleton.Model.volume X] pullToSide C.core k (simplexMap C q G k hside '' positiveWeights) := by
  rw [simplexMap_open_trace, TrianglePatch.face, hx, hy, hz]
  exact projected_triangle_ae_interior X _ _ _
    (NativeTriangle.descendant_det_ne (triangle_nondegenerate P q.1) q.2.property)

/-- Every common-depth clipped leaf has a closed simplex on its actual
compact piece, whose open face realizes the prescribed native patch. -/
theorem exists_closed_leaf (C : CompatibleCore A) (q : RefinedFace P d)
    (patch : TrianglePatch X) (hx : patch.x = q.2.val.x) (hy : patch.p = q.2.val.y) (hz : patch.q = q.2.val.z) :
    ∃ (k : Fin C.core.count) (G : ClosedPolygon C.compression P q.1.1)
      (hside : ∀ u : ℍ, coordinates u ∈ interior q.1.1.val → X.projection u ∈ C.core.side k),
      patch.face =ᵐ[PaperSkeleton.Model.volume X] pullToSide C.core k (simplexMap C q G k hside '' positiveWeights) := by
  obtain ⟨k, hk⟩ := exists_polygon_side C.core P q.1.1
  obtain ⟨G⟩ := exists_closed_polygon C.compression P q.1.1
  exact ⟨k, G, hk, simplexMap_patch_trace C q G k hk patch hx hy hz⟩

end Bolza.TorusTwoHoledCutClosedLeaf
