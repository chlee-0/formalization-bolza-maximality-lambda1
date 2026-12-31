/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedSlotFibre
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedEdgeFibre
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedVertexFibre
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedSlotLabels

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedCutIncidence

open Set Topology Model Geodesics
open CutMeshClosedFan CutMeshFaceFibres CutMeshFaceSlots CutMeshPolygonMarks CutMeshTriangleBoundary
open CutMeshEqualityPantsNativeHeight CutMeshEqualityPantsNativeFineFan
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsNativeRefinementBoundary
open CutMeshEqualityPantsNativeEdgeSupport CutMeshEqualityPantsNativeRefinedIncidence
open CutMeshEqualityPantsRefinedDeckSpokes CutMeshEqualityPantsRefinedFanSlots
open CutMeshEqualityPantsRefinedSlotLabels CutMeshEqualityPantsRefinedEdgeFibre
open CutMeshEqualityPantsRefinedSlotFibre CutMeshEqualityPantsRefinedVertexFibre
open CutTopologyCuffAxes CutTopologyCuffCylinder
open ThinPartFanMeasure
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

/-- Open-edge contact identifies the actual closed attaching maps,
with unordered endpoint pairs transported by the same deck map. -/
theorem refined_edges_attach_of_open_contact (P : MarkedPolygonFamily A D x) (n : ℕ)
    {q r : FanFace P} {S U : NativeTriangle}
    (hS : S ∈ (fanTriangle P q).descendants n) (hU : U ∈ (fanTriangle P r).descendants n)
    {a b d e : ℍ} (ha : s(a, b) ∈ triangleEdges S) (hb : s(d, e) ∈ triangleEdges U)
    {u : faceDomain P q} {v : faceDomain P r}
    (hu : u.val ∈ openSpoke a b) (hv : v.val ∈ openSpoke d e)
    (h : closedFaceMap P q u = closedFaceMap P r v) :
    ∃ g : X.group, s((g : ℍ ≃ᵢ ℍ) a, (g : ℍ ≃ᵢ ℍ) b) = s(d, e) ∧
      (g : ℍ ≃ᵢ ℍ) '' spoke a b = spoke d e ∧
      (g : ℍ ≃ᵢ ℍ) '' openSpoke a b = openSpoke d e ∧
      ∀ (w : faceDomain P q) (z : faceDomain P r),
        w.val ∈ spoke a b → (g : ℍ ≃ᵢ ℍ) w.val = z.val →
          closedFaceMap P q w = closedFaceMap P r z := by
  rcases refined_edge_contact_in_parent_or_slots P n hS hU ha hb hu hv h with
    ⟨hqr, hp⟩ | ⟨i, j, hui, hvj, _, hai, hbj⟩
  · subst r
    refine ⟨1, hp, ?_, ?_, fun w z _ hwz => congrArg (closedFaceMap P q) (Subtype.ext hwz)⟩
    · change id '' spoke a b = spoke d e
      rw [image_id]
      rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact spoke_symm _ _
    · change id '' openSpoke a b = openSpoke d e
      rw [image_id]
      exact openSpoke_eq_of_pair_eq hp
  · exact matching_refined_subedge_deck P n hui hvj h hai hbj hu hv

/-- Intersecting open images define one cell in the compact cut. -/
theorem refined_open_edge_images_eq_of_contact (P : MarkedPolygonFamily A D x) (n : ℕ)
    {q r : FanFace P} {S U : NativeTriangle}
    (hS : S ∈ (fanTriangle P q).descendants n) (hU : U ∈ (fanTriangle P r).descendants n)
    {a b d e : ℍ} (ha : s(a, b) ∈ triangleEdges S) (hb : s(d, e) ∈ triangleEdges U)
    (h : (closedFaceMap P q '' (Subtype.val ⁻¹' openSpoke a b) ∩
      closedFaceMap P r '' (Subtype.val ⁻¹' openSpoke d e)).Nonempty) :
    closedFaceMap P q '' (Subtype.val ⁻¹' openSpoke a b) =
      closedFaceMap P r '' (Subtype.val ⁻¹' openSpoke d e) := by
  obtain ⟨_, ⟨u, hu, huz⟩, ⟨v, hv, hvz⟩⟩ := h
  obtain ⟨g, _, _, hopen, hcut⟩ :=
    refined_edges_attach_of_open_contact P n hS hU ha hb hu hv (huz.trans hvz.symm)
  let G : ℍ ≃ᵢ ℍ := g
  have hr : openSpoke d e ⊆ faceDomain P r :=
    (openSpoke_subset_spoke d e).trans
      ((edge_spoke_subset_region hb).trans (NativeTriangle.descendant_region_subset hU))
  have hq : openSpoke a b ⊆ faceDomain P q :=
    (openSpoke_subset_spoke a b).trans
      ((edge_spoke_subset_region ha).trans (NativeTriangle.descendant_region_subset hS))
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw' : G w.val ∈ openSpoke d e := hopen.le ⟨w.val, hw, rfl⟩
    let z : faceDomain P r := ⟨G w.val, hr hw'⟩
    exact ⟨z, hw', (hcut w z (openSpoke_subset_spoke a b hw) rfl).symm⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨p, hp, heq⟩ := hopen.symm.le hz
    let w : faceDomain P q := ⟨p, hq hp⟩
    exact ⟨w, hp, hcut w z (openSpoke_subset_spoke a b hp) heq⟩

/-- Every projected refined vertex is disjoint from every projected
open edge at the same depth. -/
theorem cut_vertex_not_mem_refined_open_edge (P : MarkedPolygonFamily A D x) (n : ℕ)
    {q r : FanFace P} {S U : NativeTriangle}
    (hS : S ∈ (fanTriangle P q).descendants n) (hU : U ∈ (fanTriangle P r).descendants n)
    {a b : ℍ} (ha : s(a, b) ∈ triangleEdges S)
    (v : faceDomain P r) (hv : v.val ∈ vertexSet U) :
    closedFaceMap P r v ∉ closedFaceMap P q '' (Subtype.val ⁻¹' openSpoke a b) := by
  rintro ⟨u, hu, h⟩
  obtain ⟨i, j, hui, hvj, _, hai, d, hbd⟩ :=
    refined_edge_vertex_contact_only_on_slots P n hS hU ha hu hv h
  exact matching_refined_vertex_not_on_open_edge P n hui hvj hai hbd hu h

/-- A refined edge has a unique native lift along its own closed
source interval whenever one representative is an open point. -/
theorem refined_edge_open_fibre (P : MarkedPolygonFamily A D x) (n : ℕ)
    {q : FanFace P} {S : NativeTriangle} (hS : S ∈ (fanTriangle P q).descendants n)
    {a b : ℍ} (ha : s(a, b) ∈ triangleEdges S)
    {u v : faceDomain P q} (hu : u.val ∈ openSpoke a b) (hv : v.val ∈ spoke a b)
    (h : closedFaceMap P q u = closedFaceMap P q v) : u.val = v.val := by
  by_cases hi : u.val ∈ interior (faceDomain P q)
  · exact faceLift_eq_of_interior_contact P hi h
  · obtain ⟨i, hui⟩ := open_edge_boundary_mem_open_slot P q n hS ha hu hi
    have hpair := descendant_edge_on_side_of_open_contact n
      (CutMeshFanCoverage.fanTriangle_determinant_ne P q.1 q.2) hS (fan_slot_edge P q i)
      ha hu ((openFaceSlot_eq_sdiff P q i).le hui).1
    exact native_slot_fibre_open_closed P q i hui (refined_slot_spoke_subset P q i n hpair hv) h

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedCutIncidence
