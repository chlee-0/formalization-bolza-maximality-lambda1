/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutMarkedClipping
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinement
import Bolza.PaperSkeleton.BersDraft.CutTopologyFrontierEdgesCover
import Bolza.PaperSkeleton.BersDraft.CutTopologyPolygonCollarSign
import Bolza.ThinPartCellRadial

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutClippedTriangles

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft
open CutMeshFanBases CutMeshFanDeterminant CutTopologyCellRegions CutTopologyPolygonBoundary
open CutTopologyActiveFaces CutTopologyFrontierEdgesCover CutTopologyNativeFanCover
open CutTopologyTriangleFanCoverage CutTopologyPolygonCollarSign CutTopologyCutCore
open CutMeshEqualityPantsNativeRefinement
open ThinPartNativeHalfspaces ThinPartTriangleSquare ThinPartCellRadial ThinPartNativeDirichlet
open TorusTwoHoledCutMarkedClipping
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {o : ℍ}

/-- One triangle for each unordered marked base of each realized region. -/
abbrev Face (P : MarkedClipping c o) := Σ R : regions P.axes o, fanBases P.marks R.val

def nativeTriangle (P : MarkedClipping c o) (q : Face P) : NativeTriangle :=
  ⟨(P.center q.1).val, baseLeft q.2, baseRight q.2⟩

theorem face_finite (P : MarkedClipping c o) : Finite (Face P) := by
  letI finiteRegions : Finite (regions P.axes o) := (regions_finite P.axes o).to_subtype
  letI finiteBases : ∀ R : regions P.axes o, Finite (fanBases P.marks R.val) :=
    fun R => (fanBases_finite P.marksFinite R.val).to_subtype
  infer_instance

private theorem frontier_bases (P : MarkedClipping c o) (R : regions P.axes o) :
    frontier R.val = ⋃ i : fanBases P.marks R.val,
      segment ℝ (coordinates (baseLeft i)) (coordinates (baseRight i)) :=
  (P.frontier_eq R).trans (union_markedSegments_eq_fanBases P.marks R.val)

private theorem bases_nonempty (P : MarkedClipping c o) (R : regions P.axes o) :
    Nonempty (fanBases P.marks R.val) := by
  have hK : IsCompact R.val := by
    rw [← P.region_eq R]
    exact weakRegion_compact P.axes o (P.center R).val
  have hv : Convex ℝ R.val := by
    rw [← P.region_eq R]
    exact weakRegion_convex P.axes o (P.center R).val
  have hi : (interior R.val).Nonempty := by
    rw [← P.region_eq R]
    exact ⟨_, (P.center R).property.2⟩
  obtain ⟨_, hns⟩ := frontier_preconnected_not_subsingleton hK hv hi
  have hn : (frontier R.val).Nonempty := by
    by_contra h
    apply hns
    rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact Set.subsingleton_empty
  obtain ⟨p, hp⟩ := hn
  rw [frontier_bases P R] at hp
  obtain ⟨i, _⟩ := mem_iUnion.mp hp
  exact ⟨i⟩

theorem region_cover (P : MarkedClipping c o) (R : regions P.axes o) :
    (⋃ i : fanBases P.marks R.val, (nativeTriangle P ⟨R, i⟩).region) = coordinates ⁻¹' R.val := by
  letI nonemptyBases : Nonempty (fanBases P.marks R.val) := bases_nonempty P R
  have hfront : frontier (weakRegion P.axes o (P.center R).val) =
      ⋃ i : fanBases P.marks R.val, segment ℝ (coordinates (baseLeft i)) (coordinates (baseRight i)) :=
    (congrArg frontier (P.region_eq R)).trans (frontier_bases P R)
  calc
    _ = coordinates ⁻¹' weakRegion P.axes o (P.center R).val :=
      (weakRegion_eq_native_triangles (P.center R).property.2 baseLeft baseRight hfront).symm
    _ = _ := congrArg (fun K => coordinates ⁻¹' K) (P.region_eq R)

theorem triangle_nondegenerate (P : MarkedClipping c o) (q : Face P) :
    determinant (nativeTriangle P q).x (nativeTriangle P q).y (nativeTriangle P q).z ≠ 0 := by
  have hm := (base_spec q.2).2
  apply determinant_ne_of_frontier_segment (P.center q.1).property.1 (P.center q.1).property.2
  · exact fun h => hm.2.2.1 (congrArg coordinates h)
  · rw [P.region_eq q.1]
    exact hm.2.2.2.1

theorem triangle_subset_region (P : MarkedClipping c o) (q : Face P) :
    (nativeTriangle P q).region ⊆ coordinates ⁻¹' q.1.val := by
  rw [← region_cover P q.1]
  exact subset_iUnion (fun i => (nativeTriangle P ⟨q.1, i⟩).region) q.2

theorem triangles_cover_cell (P : MarkedClipping c o) :
    (⋃ q : Face P, (nativeTriangle P q).region) = cell X.group o := by
  ext u
  constructor
  · intro hu
    obtain ⟨q, hq⟩ := mem_iUnion.mp hu
    have h : coordinates u ∈ q.1.val := triangle_subset_region P q hq
    have hc : coordinates u ∈ coordinateCell X.group o := by
      rw [← regions_cover P.axes o]
      exact mem_iUnion.mpr ⟨q.1, h⟩
    exact (coordinates_mem_cell X.group o u).mp hc
  · intro hu
    have hc : coordinates u ∈ coordinateCell X.group o := (coordinates_mem_cell X.group o u).mpr hu
    rw [← regions_cover P.axes o] at hc
    obtain ⟨R, hR⟩ := mem_iUnion.mp hc
    have h : u ∈ ⋃ i : fanBases P.marks R.val, (nativeTriangle P ⟨R, i⟩).region :=
      (region_cover P R).symm.le hR
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨⟨R, i⟩, hi⟩

/-- The open native triangles project away from every true cuff. -/
theorem triangle_interior_off_cuffs (P : MarkedClipping c o) (q : Face P) {u : ℍ}
    (hu : u ∈ interior (nativeTriangle P q).region) :
    X.projection u ∈ (⋃ i, range (c i).path)ᶜ := by
  have hu' : coordinates u ∈ interior q.1.val := by
    apply mem_interior_iff_mem_nhds.mpr
    have ho : IsOpen (coordinates '' interior (nativeTriangle P q).region) :=
      coordinates_openMap _ isOpen_interior
    exact Filter.mem_of_superset (ho.mem_nhds (mem_image_of_mem coordinates hu))
      (image_subset_iff.mpr (interior_subset.trans (triangle_subset_region P q)))
  rw [← P.region_eq q.1] at hu'
  have h := projection_mem_cuffComplement_of_coordinates_mem_interior (A := P.axes)
    (P.center q.1).property.1 hu'
  change X.projection u ∈ (⋃ i, range ((c ∘ P.index) i).path)ᶜ at h
  rwa [cuff_trace_eq P] at h

end Bolza.TorusTwoHoledCutClippedTriangles
