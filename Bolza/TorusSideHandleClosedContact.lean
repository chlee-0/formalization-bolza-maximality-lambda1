/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleClosedLabels
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSimplexSides

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleClosedContact

open Set Topology Convexity
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval (edge_positive_or_vertex)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsSimplexSides (face_positive_or_side)
open TorusSideHandleClosedLabels

variable {Y : Type} [TopologicalSpace Y] {f : ℕ}

theorem corner_mem_closed_slot (G : Fin f → C(FaceDomain, Y)) (q : Fin f) (i : Fin 3) :
    cornerPoint G (q, i) ∈ range (slotMap G (q, i)) := by
  refine ⟨StdSimplex.single 0, ?_⟩
  change G q (StdSimplex.map (sideCorner i) (StdSimplex.single 0)) = G q (StdSimplex.single i)
  simp [StdSimplex.map_single, sideCorner]

theorem positive_face_avoids_corners (G : Fin f → C(FaceDomain, Y))
    (hfs : ∀ q p, Disjoint (G q '' positiveWeights) (range (slotMap G p))) (q : Fin f) :
    Disjoint (G q '' positiveWeights) (range (cornerPoint G)) := by
  apply disjoint_left.mpr
  rintro x hx ⟨⟨r, i⟩, rfl⟩
  exact disjoint_left.mp (hfs q (r, i)) hx (corner_mem_closed_slot G r i)

private theorem slot_point_positive (G : Fin f → C(FaceDomain, Y)) (p : Fin f × Fin 3)
    {t : EdgeDomain} (h : slotMap G p t ∉ range (cornerPoint G)) : t ∈ positiveWeights := by
  rcases edge_positive_or_vertex t with ht | ⟨j, rfl⟩
  · exact ht
  · exfalso
    apply h
    refine ⟨(p.1, sideCorner p.2 j), ?_⟩
    change G p.1 (StdSimplex.single (sideCorner p.2 j)) =
      G p.1 (StdSimplex.map (sideCorner p.2) (StdSimplex.single j))
    rw [StdSimplex.map_single]

/-- A point common to two distinct closed faces away from the corners
belongs to a shared open edge. -/
theorem dual_adj_of_closed_contact (G : Fin f → C(FaceDomain, Y))
    (hff : Pairwise fun q r => Disjoint (G q '' positiveWeights) (G r '' positiveWeights))
    (hfs : ∀ q p, Disjoint (G q '' positiveWeights) (range (slotMap G p)))
    (hss : ∀ p r, (openSlot G p ∩ openSlot G r).Nonempty → openSlot G p = openSlot G r)
    {q r : Fin f} (hqr : q ≠ r) {x : Y}
    (hx : x ∉ range (cornerPoint G)) (hq : x ∈ range (G q)) (hr : x ∈ range (G r)) :
    (dual (faceEdge G)).Adj q r := by
  obtain ⟨u, hu⟩ := hq
  obtain ⟨v, hv⟩ := hr
  rcases face_positive_or_side u with hp | ⟨i, s, rfl⟩ <;>
    rcases face_positive_or_side v with hs | ⟨j, t, rfl⟩
  · exact (disjoint_left.mp (hff hqr) ⟨u, hp, hu⟩ ⟨v, hs, hv⟩).elim
  · exact (disjoint_left.mp (hfs q (r, j)) ⟨u, hp, hu⟩ ⟨t, hv⟩).elim
  · exact (disjoint_left.mp (hfs r (q, i)) ⟨v, hs, hv⟩ ⟨s, hu⟩).elim
  · have hsu := slot_point_positive G (q, i) (t := s) (fun h => hx (hu ▸ h))
    have hsv := slot_point_positive G (r, j) (t := t) (fun h => hx (hv ▸ h))
    exact ⟨hqr, i, j, (faceEdge_eq_iff G q r i j).mpr (hss _ _ ⟨x, ⟨s, hsu, hu⟩, ⟨t, hsv, hv⟩⟩)⟩

end Bolza.TorusSideHandleClosedContact
