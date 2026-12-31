/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutBoundaryCornerSupport
public import Bolza.TorusTwoHoledCutCoarseSideTransport
import all Bolza.TorusSideHandleMatchedSubedges
import Bolza.TorusTwoHoledCutRefinedInteriorContact
import Bolza.PaperSkeleton.BersDraft.CutMeshExistNativeSubedges
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSideConverse
import Bolza.PaperSkeleton.ClosedGeodesicsLoops
import Bolza.ThinPartFanMeasure

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutProjectedEdgeContact

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.BersDraft
open PaperSkeleton.ClosedGeodesicsLoops (projection_invariant)
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsNativeRefinementBoundary
open CutMeshEqualityPantsNativeEdgeSupport CutMeshEqualityPantsNativeChildSide CutMeshTriangleBoundary
open CutMeshExistNativeSubedges
open CutMeshEqualityPantsNativeSideConverse (edge_end_ne)
open ThinPartFanTriangles ThinPartNativeDirichlet
open ThinPartFanMeasure (spoke)
open TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedTriangles TorusTwoHoledCutClippedRefinement
open TorusTwoHoledCutCoarseInteriorContact TorusTwoHoledCutCoarseSideTransport
open TorusTwoHoledCutBoundaryCornerSupport TorusTwoHoledCutRefinedInteriorContact
open TorusSideHandleMatchedSubedges
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {o : ℍ}
variable {P : MarkedClipping c o} {d : ℕ}

private theorem root_subset_cell (q : Face P) : (nativeTriangle P q).region ⊆ cell X.group o := by
  rw [← triangles_cover_cell P]
  exact subset_iUnion (fun r : Face P => (nativeTriangle P r).region) q

/-- At a projected contact, two boundary leaf spokes have identical
projected open images. The deck comparison is made on their coarse
sides before using the common midpoint subdivision. -/
theorem projected_openSpokes_eq_of_coarse_boundary
    (transport : CoarseSideTransport P) (boundary : OpenLeafBoundarySide P d)
    (p r : RefinedFace P d) {a b j l u v : ℍ}
    (hab : s(a, b) ∈ triangleEdges p.2.val) (hjl : s(j, l) ∈ triangleEdges r.2.val)
    (hu : u ∈ openSpoke a b) (hv : v ∈ openSpoke j l)
    (huB : u ∉ interior (nativeTriangle P p.1).region)
    (hvB : v ∉ interior (nativeTriangle P r.1).region)
    (he : X.projection u = X.projection v) :
    X.projection '' openSpoke a b = X.projection '' openSpoke j l := by
  obtain ⟨x, y, hxy, hux, hsub⟩ := boundary p hab hu huB
  obtain ⟨z, w, hzw, hvz, hsub'⟩ := boundary r hjl hv hvB
  obtain ⟨g, hg, hm⟩ := transport p.1 r.1 hxy hzw hux hvz he
  let D : ℍ ≃ᵢ ℍ := g
  have hs (t : ℍ) (ht : t ∈ spoke a b) : t ∈ cell X.group o :=
    leaf_subset_cell p (edge_spoke_subset_region hab ht)
  have ha := hs a ((spoke_mem_iff _ _ _).mpr (left_mem_segment ℝ _ _))
  have hb := hs b ((spoke_mem_iff _ _ _).mpr (right_mem_segment ℝ _ _))
  have htarget : s(D a, D b) ∈ CutMeshEqualityPantsNativeEdgeRefinement.edgePairs d z w :=
    translated_pair D hm hsub
  have ht (t : ℍ) (h : t ∈ spoke (D a) (D b)) : t ∈ cell X.group o :=
    root_subset_cell r.1 (edge_spoke_subset_region hzw (refined_spoke_subset htarget h))
  have hga := ht (D a) ((spoke_mem_iff _ _ _).mpr (left_mem_segment ℝ _ _))
  have hgb := ht (D b) ((spoke_mem_iff _ _ _).mpr (right_mem_segment ℝ _ _))
  have hd := NativeTriangle.descendant_det_ne (triangle_nondegenerate P p.1) p.2.property
  have hE := matched_subedges_of_open_contact o g hm (triangle_nondegenerate P r.1) hzw
    hsub hsub' (edge_end_ne _ hd hab) ha hb hga hgb hu hv hg
  rw [← hE, image_image]
  exact congrArg (fun F : ℍ → X.carrier => F '' openSpoke a b) (funext (projection_invariant X g)).symm

theorem projected_openSpokes_eq_of_upstream
    (transport : CoarseSideTransport P) (boundary : OpenLeafBoundarySide P d)
    (p r : RefinedFace P d) {a b j l u v : ℍ}
    (hab : s(a, b) ∈ triangleEdges p.2.val) (hjl : s(j, l) ∈ triangleEdges r.2.val)
    (hu : u ∈ openSpoke a b) (hv : v ∈ openSpoke j l) (he : X.projection u = X.projection v) :
    X.projection '' openSpoke a b = X.projection '' openSpoke j l := by
  by_cases huI : u ∈ interior (nativeTriangle P p.1).region
  · rw [descendant_spokes_eq_of_coarse_interior (p := p) (r := r) hab hjl hu hv huI he]
  by_cases hvI : v ∈ interior (nativeTriangle P r.1).region
  · rw [descendant_spokes_eq_of_coarse_interior (p := r) (r := p) hjl hab hv hu hvI he.symm]
  exact projected_openSpokes_eq_of_coarse_boundary transport boundary p r hab hjl hu hv huI hvI he

end Bolza.TorusTwoHoledCutProjectedEdgeContact
