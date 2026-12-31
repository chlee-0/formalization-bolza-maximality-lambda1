/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutCoarseSlotIncidence
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinedIncidence
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeEdgeSupport

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutCoarseInteriorContact

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft
open CutMeshEqualityPantsNativeChildSide CutMeshEqualityPantsNativeHeight
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsNativeRefinementBoundary
open CutMeshEqualityPantsNativeEdgeSupport CutMeshEqualityPantsNativeRefinedIncidence CutMeshTriangleBoundary
open TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedTriangles TorusTwoHoledCutClippedRefinement
open TorusTwoHoledCutCoarseSlotIncidence
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {o : ℍ}
variable {P : MarkedClipping c o} {d : ℕ}

/-- A contact in the interior of a coarse parent reduces to the
checked conforming midpoint subdivision in that one lift. -/
theorem descendant_spokes_eq_of_coarse_interior {p r : RefinedFace P d}
    {a b j l u v : ℍ} (hab : s(a, b) ∈ triangleEdges p.2.val)
    (hjl : s(j, l) ∈ triangleEdges r.2.val)
    (hu : u ∈ openSpoke a b) (hv : v ∈ openSpoke j l)
    (hI : u ∈ interior (nativeTriangle P p.1).region)
    (he : X.projection u = X.projection v) :
    openSpoke a b = openSpoke j l := by
  have h := NativeTriangle.descendant_region_subset r.2.property
    (edge_spoke_subset_region hjl (openSpoke_subset_spoke j l hv))
  obtain ⟨hp, huv⟩ := coarse_eq_of_projected_contact hI h he
  have h' : r.2.val ∈ (nativeTriangle P p.1).descendants d := by
    rw [hp]
    exact r.2.property
  have hv' : u ∈ openSpoke j l := by rwa [huv]
  exact openSpoke_eq_of_pair_eq (descendant_edges_eq_of_open_contact d
    (triangle_nondegenerate P p.1) p.2.property h' hab hjl hu hv')

theorem descendant_corner_avoids_open_edge_of_coarse_interior {p r : RefinedFace P d}
    {a b u v : ℍ} (hu : u ∈ vertexSet p.2.val) (hab : s(a, b) ∈ triangleEdges r.2.val)
    (hv : v ∈ openSpoke a b)
    (hI : u ∈ interior (nativeTriangle P p.1).region ∨
      v ∈ interior (nativeTriangle P r.1).region) :
    X.projection u ≠ X.projection v := by
  intro he
  have huR := NativeTriangle.descendant_region_subset p.2.property (vertexSet_subset_region _ hu)
  have hvR := NativeTriangle.descendant_region_subset r.2.property
    (edge_spoke_subset_region hab (openSpoke_subset_spoke a b hv))
  have h : p.1 = r.1 ∧ u = v := by
    rcases hI with hp | hp
    · exact coarse_eq_of_projected_contact hp hvR he
    · obtain ⟨hq, huv⟩ := coarse_eq_of_projected_contact hp huR he.symm
      exact ⟨hq.symm, huv.symm⟩
  have hr : r.2.val ∈ (nativeTriangle P p.1).descendants d := by
    rw [h.1]
    exact r.2.property
  apply descendant_vertex_not_mem_open_edge d (triangle_nondegenerate P p.1) p.2.property hr hu hab
  rwa [h.2]

end Bolza.TorusTwoHoledCutCoarseInteriorContact
