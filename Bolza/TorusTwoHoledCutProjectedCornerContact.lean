/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutCoarseSideTransport
public import Bolza.TorusTwoHoledCutBoundaryCornerSupport
import Bolza.TorusSideHandleMatchedSubedges

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutProjectedCornerContact

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.BersDraft
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsNativeRefinementBoundary
open CutMeshEqualityPantsNativeEdgeRefinement CutMeshEqualityPantsNativeHeight CutMeshTriangleBoundary
open TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedTriangles TorusTwoHoledCutClippedRefinement
open TorusTwoHoledCutCoarseInteriorContact TorusTwoHoledCutBoundaryCornerSupport TorusTwoHoledCutCoarseSideTransport
open TorusSideHandleMatchedSubedges
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {o : ℍ}
variable {P : MarkedClipping c o} {d : ℕ}

/-- A refined corner misses every projected open leaf edge. In the
boundary case the native transport sends the corner to a vertex of the
same common-depth subdivision as the target edge. -/
theorem projected_corner_avoids_refined_edge_of_upstream
    (transport : CoarseSideTransport P) (boundary : OpenLeafBoundarySide P d)
    (root : CoarseVertexAvoidsOpenSide P)
    (p r : RefinedFace P d) {a b u v : ℍ}
    (hu : u ∈ vertexSet p.2.val) (hab : s(a, b) ∈ triangleEdges r.2.val) (hv : v ∈ openSpoke a b) :
    X.projection u ≠ X.projection v := by
  by_cases hI : u ∈ interior (nativeTriangle P p.1).region ∨
      v ∈ interior (nativeTriangle P r.1).region
  · exact descendant_corner_avoids_open_edge_of_coarse_interior (p := p) (r := r) hu hab hv hI
  have huB : u ∉ interior (nativeTriangle P p.1).region := fun h => hI (Or.inl h)
  have hvB : v ∉ interior (nativeTriangle P r.1).region := fun h => hI (Or.inr h)
  obtain ⟨j, l, hjl, hvl, hs⟩ := boundary r hab hv hvB
  rcases boundary_corner_support p hu huB with h | ⟨x, y, z, hxy, hux, hsub⟩
  · exact root p.1 r.1 h hjl hvl
  · intro he
    obtain ⟨g, hg, hmatch⟩ := transport p.1 r.1 hxy hjl hux hvl he
    have havoid := matched_vertex_avoids_open_subedge (g : ℍ ≃ᵢ ℍ) hmatch
      (triangle_nondegenerate P r.1) hjl hsub hs
    apply havoid
    rwa [hg]

end Bolza.TorusTwoHoledCutProjectedCornerContact
