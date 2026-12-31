/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutClippedRefinement
public import Bolza.TorusTwoHoledCutIndexedCore
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativePatchTrace
import Bolza.PaperSkeleton.BersDraft.CutTopologyPolygonInteriorDomain
import Bolza.ThinPartCellRadial

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutClippedSidePatches

open Set Topology MeasureTheory PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft
open CutTopologyCutCore CutTopologyTriangleProjection CutTopologyCellRegions CutTopologyPolygonBoundary
open CutTopologyPolygonInteriorDomain CutMeshEqualityPantsNativePatchTrace
open CutMeshEqualityPantsNativeRefinement
open ThinPartNativeHalfspaces ThinPartCellRadial
open TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedTriangles TorusTwoHoledCutClippedRefinement
open TorusTwoHoledCutIndexedCore
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {o : ℍ} {A : Collars c}

/-- Pick the actual open side containing the projection of the connected
interior of each parent polygon. -/
theorem exists_polygon_side (D : Core A) (P : MarkedClipping c o) (R : regions P.axes o) :
    ∃ k : Fin D.count, ∀ u : ℍ, coordinates u ∈ interior R.val → X.projection u ∈ D.side k := by
  let z := (P.center R).val
  let V := polygonProjection '' interiorDomain P.axes o z
  have hpre : IsPreconnected V :=
    interiorDomain_preconnected.image _ polygonProjection_continuous.continuousOn
  have hcov : V ⊆ ⋃ j, D.side j := by
    rintro _ ⟨u, hu, rfl⟩
    have h := polygonProjection_mem_complement (A := P.axes) (P.center R).property.1 ⟨u, hu⟩
    change polygonProjection u ∈ (⋃ i, range ((c ∘ P.index) i).path)ᶜ at h
    rwa [cuff_trace_eq P, ← D.cover] at h
  let p : weakRegion P.axes o z := ⟨coordinates z, interior_subset (P.center R).property.2⟩
  have hp : polygonProjection p ∈ V := mem_image_of_mem _ (P.center R).property.2
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hcov hp)
  let W := ⋃ j : {j : Fin D.count // j ≠ k}, D.side j.val
  have hW : IsOpen W := isOpen_iUnion fun j : {j : Fin D.count // j ≠ k} => D.sideOpen j.val
  have hd : Disjoint (D.side k) W := by
    apply disjoint_left.mpr
    rintro x hx hW
    obtain ⟨j, hj⟩ := mem_iUnion.mp hW
    exact disjoint_left.mp (D.sideDisjoint j.property) hj hx
  have hVU : V ⊆ D.side k ∪ W := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov hx)
    by_cases he : j = k
    · exact Or.inl (he ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, he⟩, hj⟩)
  have hsub := hpre.subset_left_of_subset_union (D.sideOpen k) hW hd hVU
    ⟨polygonProjection p, hp, hk⟩
  refine ⟨k, fun u hu => ?_⟩
  rw [← P.region_eq R] at hu
  let v : weakRegion P.axes o z := ⟨coordinates u, interior_subset hu⟩
  have hv : polygonLift v = u := coordinates_injective (coordinates_polygonLift v)
  have hm := hsub (mem_image_of_mem polygonProjection (show v ∈ interiorDomain P.axes o z from hu))
  change X.projection (polygonLift v) ∈ D.side k at hm
  rwa [hv] at hm

private theorem leaf_interior_in_polygon (P : MarkedClipping c o) {d : ℕ}
    (q : RefinedFace P d) {u : ℍ} (hu : u ∈ interior q.2.val.region) :
    coordinates u ∈ interior q.1.1.val := by
  apply mem_interior_iff_mem_nhds.mpr
  have ho := coordinates_openMap _ (isOpen_interior : IsOpen (interior q.2.val.region))
  exact Filter.mem_of_superset (ho.mem_nhds (mem_image_of_mem coordinates hu))
    (image_subset_iff.mpr (interior_subset.trans
      ((NativeTriangle.descendant_region_subset q.2.property).trans (triangle_subset_region P q.1))))

/-- The actual clipped native patches cover each cut side almost
everywhere when indexed by the side of their parent polygon. -/
theorem exists_side_patches (D : Core A) (P : MarkedClipping c o) :
    ∃ (d : ℕ) (patch : RefinedFace P d → TrianglePatch X)
      (label : RefinedFace P d → Fin D.count),
      (∀ q, (patch q).x = q.2.val.x ∧ (patch q).p = q.2.val.y ∧ (patch q).q = q.2.val.z) ∧
      ∀ k, D.side k =ᵐ[PaperSkeleton.Model.volume X] ⋃ q : {q // label q = k}, (patch q.val).face := by
  classical
  choose k hk using exists_polygon_side D P
  obtain ⟨d, patch, hpatch⟩ := exists_clipped_patches P
  let label (q : RefinedFace P d) := k q.1.1
  refine ⟨d, patch, label, hpatch, fun j => ?_⟩
  letI finiteLeaves : Finite (RefinedFace P d) := refinedFace_finite P d
  have ht (q : RefinedFace P d) : (patch q).face =ᵐ[PaperSkeleton.Model.volume X]
      X.projection '' interior q.2.val.region := by
    rw [TrianglePatch.face, (hpatch q).1, (hpatch q).2.1, (hpatch q).2.2]
    exact projected_triangle_ae_interior X _ _ _
      (NativeTriangle.descendant_det_ne (triangle_nondegenerate P q.1) q.2.property)
  have ha : ∀ᵐ x ∂(PaperSkeleton.Model.volume X), ∀ q,
      x ∈ (patch q).face ↔ x ∈ X.projection '' interior q.2.val.region := ae_all_iff.mpr ht
  have hs (q : RefinedFace P d) : X.projection '' interior q.2.val.region ⊆ D.side (label q) := by
    rintro _ ⟨u, hu, rfl⟩
    exact hk q.1.1 u (leaf_interior_in_polygon P q hu)
  filter_upwards [ha] with x hx
  constructor
  · intro hj
    have h : x ∈ ⋃ q, (patch q).face := by rw [clipped_patches_cover P d patch hpatch]; exact mem_univ _
    obtain ⟨q, hq⟩ := mem_iUnion.mp h
    have hlabel : label q = j := by
      by_contra hn
      exact disjoint_left.mp (D.sideDisjoint hn) (hs q ((hx q).mp hq)) hj
    exact mem_iUnion.mpr ⟨⟨q, hlabel⟩, hq⟩
  · intro hy
    obtain ⟨q, hq⟩ := mem_iUnion.mp hy
    have h := hs q.val ((hx q.val).mp hq)
    have hlabel : label q.val = j := q.property
    rw [hlabel] at h
    exact h

end Bolza.TorusTwoHoledCutClippedSidePatches
