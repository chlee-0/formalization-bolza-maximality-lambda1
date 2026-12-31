/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleConnectedCover
public import Bolza.TorusSideHandleClosedContact
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsTriangleCoordinates

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleDualConnected

open Set Topology Convexity
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsTriangleCoordinates (positiveWeights_dense)
open TorusSideHandleClosedLabels TorusSideHandleClosedContact TorusSideHandleConnectedCover

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {f : ℕ}

theorem positive_faces_dense_in_cover (G : Fin f → C(FaceDomain, Y)) {U : Set Y}
    (hcover : U ⊆ ⋃ q, range (G q))
    (hpos : ∀ q, G q '' positiveWeights ⊆ U)
    (hfs : ∀ q p, Disjoint (G q '' positiveWeights) (range (slotMap G p))) :
    U ⊆ closure (U \ range (cornerPoint G)) := by
  intro x hx
  obtain ⟨q, t, rfl⟩ := mem_iUnion.mp (hcover hx)
  have hs : G q '' positiveWeights ⊆ U \ range (cornerPoint G) :=
    fun _ hy => ⟨hpos q hy, fun hz => disjoint_left.mp (positive_face_avoids_corners G hfs q) hy hz⟩
  exact closure_mono hs
    (image_closure_subset_closure_image (G q).continuous ⟨t, positiveWeights_dense t, rfl⟩)

/-- The dual graph is connected once the interior minus its corner
points is preconnected. Only the unlabelled simplex contacts enter. -/
theorem dual_connected_of_deleted (G : Fin f → C(FaceDomain, Y)) {U : Set Y}
    (hU : U.Nonempty) (hdeleted : IsPreconnected (U \ range (cornerPoint G)))
    (hcover : U ⊆ ⋃ q, range (G q)) (hpos : ∀ q, G q '' positiveWeights ⊆ U)
    (hff : Pairwise fun q r => Disjoint (G q '' positiveWeights) (G r '' positiveWeights))
    (hfs : ∀ q p, Disjoint (G q '' positiveWeights) (range (slotMap G p)))
    (hss : ∀ p r, (openSlot G p ∩ openSlot G r).Nonempty → openSlot G p = openSlot G r) :
    (dual (faceEdge G)).Connected := by
  letI faceDomainNonempty : Nonempty FaceDomain := ⟨StdSimplex.single 0⟩
  obtain ⟨t, ht⟩ := (positiveWeights_dense : Dense (positiveWeights : Set FaceDomain)).nonempty
  have hm (q : Fin f) : G q t ∈ U \ range (cornerPoint G) := by
    have hp : G q t ∈ G q '' positiveWeights := mem_image_of_mem (G q) ht
    exact ⟨hpos q hp, fun hc => disjoint_left.mp (positive_face_avoids_corners G hfs q) hp hc⟩
  obtain ⟨x, hx⟩ := hU
  obtain ⟨q, _⟩ := mem_iUnion.mp (hcover hx)
  have hd : IsConnected (U \ range (cornerPoint G)) := ⟨⟨G q t, hm q⟩, hdeleted⟩
  apply connected_of_closed_cover (dual (faceEdge G)) hd (fun r => range (G r))
    (fun r => (isCompact_range (G r).continuous).isClosed)
    (sdiff_subset.trans hcover) (fun r => ⟨G r t, hm r, mem_range_self t⟩)
  rintro p r ⟨y, hy, hyp, hyr⟩
  by_cases hpr : p = r
  · subst r
    exact SimpleGraph.Reachable.refl p
  · exact (dual_adj_of_closed_contact G hff hfs hss hpr hy.2 hyp hyr).reachable

end Bolza.TorusSideHandleDualConnected
