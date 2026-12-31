/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledGeomClippedParentSides
import all Bolza.TorusSideHandleMatchedSubedges
import Bolza.PaperSkeleton.BersDraft.CutMeshExistNativeSubedges

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomClippedSubedgeTransport

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshTriangleBoundary
open PaperSkeleton.BersDraft.CutMeshExistRefinedFaceLabels (nativeCorner)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeChildSide
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeEdgeRefinement
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinement
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinementBoundary
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeEdgeSupport
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinedIncidence
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeHeight (spoke_left spoke_right vertexSet)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSideConverse (edge_end_ne)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedDeckSpokes
open PaperSkeleton.BersDraft.CutMeshExistNativeSubedges (refined_spoke_subset refined_openSpoke_subset)
open TorusSideHandleMatchedSubedges
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutCompatibleCore TorusTwoHoledCutMarkedClipping
open TorusTwoHoledCutClippedTriangles TorusTwoHoledCutClippedRefinement
open TorusTwoHoledGeomClippedFaceSelection TorusTwoHoledGeomClippedLeafParameters
open TorusTwoHoledGeomClippedParentReadout TorusTwoHoledGeomClippedParentSides
open ThinPartNativeDirichlet ThinPartFanMeasure
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {C : CompatibleCore A} {M : MarkedClipping c o} {d : ℕ}

private theorem transported_refined_side {q r : Face M} {i j : Fin 3} (g : X.group) {a b : ℍ}
    (hpair : s((g : ℍ ≃ᵢ ℍ) (nativeCorner (nativeTriangle M q) i),
        (g : ℍ ≃ᵢ ℍ) (nativeCorner (nativeTriangle M q) (i + 1))) =
      s(nativeCorner (nativeTriangle M r) j, nativeCorner (nativeTriangle M r) (j + 1)))
    (ha : s(a, b) ∈ edgePairs d (nativeCorner (nativeTriangle M q) i)
      (nativeCorner (nativeTriangle M q) (i + 1))) (hne : a ≠ b) :
    ∃ U ∈ (nativeTriangle M r).descendants d,
      s((g : ℍ ≃ᵢ ℍ) a, (g : ℍ ≃ᵢ ℍ) b) ∈ triangleEdges U ∧
      (g : ℍ ≃ᵢ ℍ) '' openSpoke a b = openSpoke ((g : ℍ ≃ᵢ ℍ) a) ((g : ℍ ≃ᵢ ℍ) b) := by
  let H : ℍ ≃ᵢ ℍ := g
  obtain ⟨U, hU, he⟩ := edgePairs_on_descendants d (nativeTriangle M r)
    (native_corner_edge (nativeTriangle M r) j) (translated_pair H hpair ha)
  have hsub : spoke a b ⊆ (nativeTriangle M q).region :=
    (refined_spoke_subset ha).trans (slotSpoke_subset_region (nativeTriangle M q) i)
  have hab : spoke a b ⊆ cell X.group o := hsub.trans (clipped_parent_subset_cell q)
  have htarget : spoke (H a) (H b) ⊆ cell X.group o :=
    (edge_spoke_subset_region he).trans
      ((NativeTriangle.descendant_region_subset hU).trans (clipped_parent_subset_cell r))
  refine ⟨U, hU, he, deck_openSpoke_of_spoke_image H hne ?_⟩
  exact deck_spoke_of_cell_endpoints X o g
    (hab (spoke_left _ _)) (hab (spoke_right _ _))
    (htarget (spoke_left _ _)) (htarget (spoke_right _ _))

/-- The contact determines a deck transport of the whole refined open
edge. The transported cut values use the same original bank. -/
theorem clipped_open_subedges_transport (S : ClippedFaceSelection C M d) (hS : OriginalSlotSewing S)
    {q r : RefinedFace M d} {a b p w₀ : ℍ}
    (ha : s(a, b) ∈ triangleEdges q.2.val) (hb : s(p, w₀) ∈ triangleEdges r.2.val)
    (u : q.2.val.region) (v : r.2.val.region)
    (hu : u.val ∈ openSpoke a b) (hv : v.val ∈ openSpoke p w₀)
    (h : parentCutPoint S q.1 (leafInParent q u) = parentCutPoint S r.1 (leafInParent r v)) :
    ∃ g : X.group, (g : ℍ ≃ᵢ ℍ) '' openSpoke a b = openSpoke p w₀ ∧
      ∀ (w : q.2.val.region) (z : r.2.val.region),
        w.val ∈ openSpoke a b → (g : ℍ ≃ᵢ ℍ) w.val = z.val →
        parentCutPoint S q.1 (leafInParent q w) = parentCutPoint S r.1 (leafInParent r z) := by
  by_cases hi : u.val ∈ interior (nativeTriangle M q.1).region ∨
      v.val ∈ interior (nativeTriangle M r.1).region
  · obtain ⟨hqr, huv⟩ := clipped_parent_interior_contact S hi h
    have hp : s(a, b) = s(p, w₀) := by
      obtain ⟨Q, q⟩ := q
      obtain ⟨R, r⟩ := r
      change Q = R at hqr
      subst R
      exact descendant_edges_eq_of_open_contact d (triangle_nondegenerate M Q)
        q.property r.property ha hb hu (huv.symm ▸ hv)
    refine ⟨1, ?_, fun w z _ hwz => ?_⟩
    · change id '' openSpoke a b = openSpoke p w₀
      rw [image_id, openSpoke_eq_of_pair_eq hp]
    · exact parent_cut_eq_of_same_polygon S (congrArg Sigma.fst hqr)
        (leafInParent q w) (leafInParent r z) hwz
  · obtain ⟨i, hui⟩ := clipped_open_edge_on_parent_side q ha hu (fun hv => hi (Or.inl hv))
    obtain ⟨j, g, hvj, hmove, hpair, hcut⟩ :=
      hS q.1 r.1 i (leafInParent q u) (leafInParent r v) hui (fun hv => hi (Or.inr hv)) h
    have ha' := descendant_edge_on_side_of_open_contact d (triangle_nondegenerate M q.1)
      q.2.property (native_corner_edge (nativeTriangle M q.1) i) ha hu
      (slotOpenSpoke_subset_slotSpoke _ _ hui)
    have hb' := descendant_edge_on_side_of_open_contact d (triangle_nondegenerate M r.1)
      r.2.property (native_corner_edge (nativeTriangle M r.1) j) hb hv
      (slotOpenSpoke_subset_slotSpoke _ _ hvj)
    have hne := edge_end_ne q.2.val
      (NativeTriangle.descendant_det_ne (triangle_nondegenerate M q.1) q.2.property) ha
    obtain ⟨U, hU, he, hopen⟩ := transported_refined_side g hpair ha' hne
    have hv' := hopen.le ⟨u.val, hu, hmove⟩
    have hp := descendant_edges_eq_of_open_contact d (triangle_nondegenerate M r.1)
      hU r.2.property he hb hv' hv
    exact ⟨g, hopen.trans (openSpoke_eq_of_pair_eq hp), fun w z hw hwz =>
      hcut (leafInParent q w) (leafInParent r z)
        (refined_openSpoke_subset d ha' hw) hwz⟩

/-- A numbered descendant vertex cannot share a cut value with the open
part of another descendant edge. -/
theorem clipped_vertex_avoids_open_subedge (S : ClippedFaceSelection C M d) (hS : OriginalSlotSewing S)
    {q r : RefinedFace M d} {a b : ℍ}
    (ha : s(a, b) ∈ triangleEdges q.2.val)
    (u : q.2.val.region) (v : r.2.val.region)
    (hu : u.val ∈ openSpoke a b) (hv : v.val ∈ vertexSet r.2.val) :
    parentCutPoint S q.1 (leafInParent q u) ≠ parentCutPoint S r.1 (leafInParent r v) := by
  intro h
  by_cases hi : u.val ∈ interior (nativeTriangle M q.1).region ∨
      v.val ∈ interior (nativeTriangle M r.1).region
  · obtain ⟨hqr, huv⟩ := clipped_parent_interior_contact S hi h
    obtain ⟨Q, q⟩ := q
    obtain ⟨R, r⟩ := r
    change Q = R at hqr
    subst R
    exact descendant_vertex_not_mem_open_edge d (triangle_nondegenerate M Q)
      r.property q.property hv ha (huv ▸ hu)
  · obtain ⟨i, hui⟩ := clipped_open_edge_on_parent_side q ha hu (fun hv => hi (Or.inl hv))
    obtain ⟨j, g, _, hmove, hpair, _⟩ :=
      hS q.1 r.1 i (leafInParent q u) (leafInParent r v) hui (fun hv => hi (Or.inr hv)) h
    have ha' := descendant_edge_on_side_of_open_contact d (triangle_nondegenerate M q.1)
      q.2.property (native_corner_edge (nativeTriangle M q.1) i) ha hu
      (slotOpenSpoke_subset_slotSpoke _ _ hui)
    have hne := edge_end_ne q.2.val
      (NativeTriangle.descendant_det_ne (triangle_nondegenerate M q.1) q.2.property) ha
    obtain ⟨U, hU, he, hopen⟩ := transported_refined_side g hpair ha' hne
    exact descendant_vertex_not_mem_open_edge d (triangle_nondegenerate M r.1)
      r.2.property hU hv he (hopen.le ⟨u.val, hu, hmove⟩)

end Bolza.TorusTwoHoledGeomClippedSubedgeTransport
