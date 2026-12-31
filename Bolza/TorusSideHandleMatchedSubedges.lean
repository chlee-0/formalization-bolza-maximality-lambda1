/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinedIncidence
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedDeckSpokes

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleMatchedSubedges

open Set PaperSkeleton.Model
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeChildSide (edge_vertices)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinement
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinementBoundary
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinedIncidence
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeHeight
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeEdgeSupport
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeEdgeRefinement
open PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedDeckSpokes
open PaperSkeleton.BersDraft.CutMeshTriangleBoundary
open ThinPartFanTriangles ThinPartTriangleSquare ThinPartNativeDirichlet
open scoped UpperHalfPlane

variable {X : Surface} {d : ℕ} {T : NativeTriangle} {a b p q : ℍ}

private theorem translated_pair (g : ℍ ≃ᵢ ℍ) {l r x y : ℍ}
    (hmatch : s(g l, g r) = s(x, y)) (hs : s(a, b) ∈ edgePairs d l r) :
    s(g a, g b) ∈ edgePairs d x y := by
  have h : s(g a, g b) ∈ edgePairs d (g l) (g r) := by
    rw [← edgePairs_image d g l r]
    exact ⟨s(a, b), hs, Sym2.map_mk _ _ _⟩
  rcases Sym2.eq_iff.mp hmatch with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · rwa [hl, hr] at h
  · rwa [hl, hr, edgePairs_comm d y x] at h

/-- A deck map matching the parent sides also matches their refined
subedges at an open contact. The refinement is taken at the same depth
on both sides of the actual Dirichlet cut. -/
theorem matched_subedges_of_open_contact (o : ℍ) (g : X.group) {l r x y u v : ℍ}
    (hmatch : s((g : ℍ ≃ᵢ ℍ) l, (g : ℍ ≃ᵢ ℍ) r) = s(x, y))
    (hT : determinant T.x T.y T.z ≠ 0) (hside : s(x, y) ∈ triangleEdges T)
    (ha : s(a, b) ∈ edgePairs d l r) (hp : s(p, q) ∈ edgePairs d x y)
    (hab : a ≠ b) (hac : a ∈ cell X.group o) (hbc : b ∈ cell X.group o)
    (hga : (g : ℍ ≃ᵢ ℍ) a ∈ cell X.group o) (hgb : (g : ℍ ≃ᵢ ℍ) b ∈ cell X.group o)
    (hu : u ∈ openSpoke a b) (hv : v ∈ openSpoke p q) (he : (g : ℍ ≃ᵢ ℍ) u = v) :
    (g : ℍ ≃ᵢ ℍ) '' openSpoke a b = openSpoke p q := by
  let H : ℍ ≃ᵢ ℍ := g
  have hspoke := deck_spoke_of_cell_endpoints X o g hac hbc hga hgb
  have hopen := deck_openSpoke_of_spoke_image H hab hspoke
  have hv' : v ∈ openSpoke (H a) (H b) := hopen.le ⟨u, hu, he⟩
  obtain ⟨S, hS, hs⟩ := edgePairs_on_descendants d T hside (translated_pair H hmatch ha)
  obtain ⟨U, hU, ht⟩ := edgePairs_on_descendants d T hside hp
  exact hopen.trans (openSpoke_eq_of_pair_eq (descendant_edges_eq_of_open_contact d hT hS hU hs ht hv' hv))

/-- A transported refinement vertex cannot occupy a matched open
subedge. Both are vertices and edges of the same native subdivision
on the target side. -/
theorem matched_vertex_avoids_open_subedge (g : ℍ ≃ᵢ ℍ) {l r x y v z : ℍ}
    (hmatch : s(g l, g r) = s(x, y))
    (hT : determinant T.x T.y T.z ≠ 0) (hside : s(x, y) ∈ triangleEdges T)
    (hv : s(v, z) ∈ edgePairs d l r) (hp : s(p, q) ∈ edgePairs d x y) :
    g v ∉ openSpoke p q := by
  obtain ⟨S, hS, hs⟩ := edgePairs_on_descendants d T hside (translated_pair g hmatch hv)
  obtain ⟨U, hU, ht⟩ := edgePairs_on_descendants d T hside hp
  exact descendant_vertex_not_mem_open_edge d hT hS hU (edge_vertices hs).1 ht

/-- Agreement of the signed cut readouts along a transported side
turns the native subedge identification into equality of open images. -/
theorem cut_images_eq_of_transported_subedge {Y : Type} (F G : ℍ → Y)
    (g : ℍ ≃ᵢ ℍ) (hopen : g '' openSpoke a b = openSpoke p q)
    (hidentify : ∀ u ∈ openSpoke a b, F u = G (g u)) :
    F '' openSpoke a b = G '' openSpoke p q := by
  rw [← hopen, image_image]
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, (hidentify u hu).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, hidentify u hu⟩

end Bolza.TorusSideHandleMatchedSubedges
