/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedSimplexData
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSimplexSides
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsTriangleCoordinates

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutSimplexFaceFrontier

open Set Topology Convexity
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval (edge_positive_or_vertex)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsSimplexSides (face_positive_or_side)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsTriangleCoordinates (positiveWeights_dense)
open TorusTwoHoledCutIndexedSimplexData

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ} {M : SurfaceMesh v e f b}

/-- The boundary of each closed simplex is attached to the lower cells. -/
theorem edge_avoids_open_face (F : SimplexData (Y := Y) M) (a : Fin e) (q : Fin f) :
    Disjoint (range (F.edgeMap a)) (F.faceMap q '' positiveWeights) := by
  apply disjoint_left.mpr
  rintro y ⟨t, rfl⟩ hy
  rcases edge_positive_or_vertex t with ht | ⟨j, rfl⟩
  · have hne : (⟨1, a⟩ : Σ d, CellIndex v e f d) ≠ ⟨2, q⟩ := by
      intro h
      have hdim : (1 : ℕ) = 2 := congrArg Sigma.fst h
      cases hdim
    have hd := F.disjointOpen (mem_univ _) (mem_univ _) hne
    exact disjoint_left.mp hd
      (show F.edgeMap a t ∈ F.edgeMap a '' positiveWeights from ⟨t, ht, rfl⟩) hy
  · rw [F.edgeVertex] at hy
    have hne : (⟨0, F.edgeCorner a j⟩ : Σ d, CellIndex v e f d) ≠ ⟨2, q⟩ := by
      intro h
      have hdim : (0 : ℕ) = 2 := congrArg Sigma.fst h
      cases hdim
    have hd := F.disjointOpen (mem_univ _) (mem_univ _) hne
    exact disjoint_left.mp hd (mem_singleton (F.vertexPoint (F.edgeCorner a j))) hy

private theorem other_face_avoids_open_face (F : SimplexData (Y := Y) M)
    {q r : Fin f} (hqr : r ≠ q) :
    Disjoint (range (F.faceMap r)) (F.faceMap q '' positiveWeights) := by
  apply disjoint_left.mpr
  rintro y ⟨t, rfl⟩ hy
  rcases face_positive_or_side t with ht | ⟨i, s, rfl⟩
  · have hne : (⟨2, r⟩ : Σ d, CellIndex v e f d) ≠ ⟨2, q⟩ := fun h =>
      hqr (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    have hd := F.disjointOpen (mem_univ _) (mem_univ _) hne
    exact disjoint_left.mp hd
      (show F.faceMap r t ∈ F.faceMap r '' positiveWeights from ⟨t, ht, rfl⟩) hy
  · rw [F.faceSide] at hy
    exact disjoint_left.mp (edge_avoids_open_face F (M.faceEdge r i) q) (mem_range_self _) hy

/-- A face interior is open because its complement is a finite union of
closed edges and the other closed faces. -/
theorem open_face_isOpen [T2Space Y] (F : SimplexData (Y := Y) M) (q : Fin f) :
    IsOpen (F.faceMap q '' positiveWeights) := by
  let C : Set Y := (⋃ a, range (F.edgeMap a)) ∪ ⋃ r : {r : Fin f // r ≠ q}, range (F.faceMap r.val)
  have hc : IsClosed C := (isClosed_iUnion_of_finite fun a : Fin e =>
    (isCompact_range (F.edgeMap a).continuous).isClosed).union
      (isClosed_iUnion_of_finite fun r : {r : Fin f // r ≠ q} =>
        (isCompact_range (F.faceMap r.val).continuous).isClosed)
  have he : F.faceMap q '' positiveWeights = Cᶜ := by
    ext y
    constructor
    · intro hy
      rintro (ha | hr)
      · obtain ⟨a, ha⟩ := mem_iUnion.mp ha
        exact disjoint_left.mp (edge_avoids_open_face F a q) ha hy
      · obtain ⟨r, hr⟩ := mem_iUnion.mp hr
        exact disjoint_left.mp (other_face_avoids_open_face F r.property) hr hy
    · intro hy
      have hcov : y ∈ ⋃ r, range (F.faceMap r) := by rw [F.coverClosed]; exact mem_univ y
      obtain ⟨r, t, rfl⟩ := mem_iUnion.mp hcov
      by_cases h : r = q
      · subst r
        rcases face_positive_or_side t with ht | ⟨i, s, rfl⟩
        · exact ⟨t, ht, rfl⟩
        · exfalso
          apply hy
          refine Or.inl (mem_iUnion.mpr ⟨M.faceEdge q i, ?_⟩)
          exact ⟨F.edgeParameter q i s, (F.faceSide q i s).symm⟩
      · exact (hy (Or.inr (mem_iUnion.mpr ⟨⟨r, h⟩, mem_range_self t⟩))).elim
  rw [he]
  exact hc.isOpen_compl

/-- Every edge occurs in a face and belongs to the closure of that face's
open simplex. -/
theorem edge_in_closed_face (F : SimplexData (Y := Y) M) (a : Fin e) :
    ∃ q : Fin f, range (F.edgeMap a) ⊆ closure (F.faceMap q '' positiveWeights) := by
  have hp : 0 < (edgeSlots M.faceEdge a).card := by
    rw [M.slotCount]
    split <;> exact Nat.zero_lt_succ _
  obtain ⟨⟨q, i⟩, hqi⟩ := Finset.card_pos.mp hp
  have he : M.faceEdge q i = a := (mem_edgeSlots M.faceEdge a (q, i)).mp hqi
  subst a
  refine ⟨q, ?_⟩
  rintro y ⟨t, rfl⟩
  let s := (F.edgeParameter q i).symm t
  have h : F.faceMap q (StdSimplex.map (sideCorner i) s) = F.edgeMap (M.faceEdge q i) t := by
    change F.faceMap q (StdSimplex.map (sideCorner i) ((F.edgeParameter q i).symm t)) = _
    rw [F.faceSide, (F.edgeParameter q i).apply_symm_apply]
  rw [← h]
  exact image_closure_subset_closure_image (F.faceMap q).continuous
    ⟨_, positiveWeights_dense _, rfl⟩

end Bolza.TorusTwoHoledCutSimplexFaceFrontier
