/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedSimplexData
public import Bolza.TorusTwoHoledGeomAffineFaceStrata
public import Bolza.TorusSideHandleClosedIncidence
import Bolza.TorusSideHandleClosedStrata
import Bolza.TorusSideHandleClosedContact

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomNumberedFaceStrata

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedSimplexData
open TorusSideHandleClosedLabels TorusSideHandleClosedIncidence
open TorusSideHandleClosedStrata TorusSideHandleClosedContact

variable {Y : Type} [TopologicalSpace Y] {f : ℕ}

private theorem numbered_cell_eq {v e f i : ℕ} {a b : CellIndex v e f i} (h : a = b) :
    (⟨i, a⟩ : Σ d, CellIndex v e f d) = ⟨i, b⟩ :=
  congrArg (Sigma.mk i) h

/-- Closed face and edge contacts imply disjointness of the numbered
open cells. Edge labels are the open images and vertex labels are the
actual corner points. -/
theorem numbered_face_strata_disjoint (G : Fin f → C(FaceDomain, Y))
    (hff : Pairwise fun q r => Disjoint (G q '' positiveWeights) (G r '' positiveWeights))
    (hfs : ∀ q p, Disjoint (G q '' positiveWeights) (range (slotMap G p)))
    (hss : ∀ p r, (openSlot G p ∩ openSlot G r).Nonempty → openSlot G p = openSlot G r)
    (hve : ∀ a b, vertexPoint G a ∉ edgeMap G b '' positiveWeights) :
    (univ : Set (Σ d, CellIndex (Nat.card (VertexLabel G)) (Nat.card (EdgeLabel G)) f d)).PairwiseDisjoint
      (fun di => openImage (vertexPoint G) (edgeMap G) G di.1 di.2) := by
  have hfv (q : Fin f) (a : Fin (Nat.card (VertexLabel G))) :
      Disjoint (G q '' positiveWeights) {vertexPoint G a} :=
    (positive_face_avoids_corners G hfs q).mono_right
      (singleton_subset_iff.mpr ((vertexNumber G).symm a).property)
  have hfe (q : Fin f) (a : Fin (Nat.card (EdgeLabel G))) :
      Disjoint (G q '' positiveWeights) (edgeMap G a '' positiveWeights) :=
    (hfs q (edgeRepresentative G a)).mono_right (image_subset_range _ _)
  have he (a : Fin (Nat.card (VertexLabel G))) (b : Fin (Nat.card (EdgeLabel G))) :
      Disjoint {vertexPoint G a} (edgeMap G b '' positiveWeights) := by
    apply disjoint_left.mpr
    intro x hx hb
    have hx' : x = vertexPoint G a := mem_singleton_iff.mp hx
    exact hve a b (hx' ▸ hb)
  intro a _ b _ hab
  rcases a with ⟨i, a⟩
  rcases b with ⟨j, b⟩
  rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j
  all_goals try first | exact Empty.elim a | exact Empty.elim b
  · apply disjoint_left.mpr
    intro x hx hy
    exact hab (numbered_cell_eq (vertexPoint_injective G
      ((mem_singleton_iff.mp hx).symm.trans (mem_singleton_iff.mp hy))))
  · exact he a b
  · exact (hfv b a).symm
  · exact (he b a).symm
  · exact distinct_edge_images_disjoint G hss (fun he => hab (numbered_cell_eq he))
  · exact (hfe b a).symm
  · exact hfv a b
  · exact hfe a b
  · exact hff (fun he => hab (numbered_cell_eq he))
end Bolza.TorusTwoHoledGeomNumberedFaceStrata
