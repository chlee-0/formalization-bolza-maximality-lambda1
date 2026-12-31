/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedCWCells
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedCWRealization

open Set Metric Topology Filter Model Geodesics Convexity
open CutMeshCellRealization CutMeshClosedFan CutMeshPolygonMarks
open CutMeshExistCharacteristic CutMeshExistRefinedCharacteristic CutMeshExistRefinedFaces
open CutMeshEqualityPantsEdgeInterval CutMeshEqualityPantsNativeEdgeSupport
open CutMeshEqualityPantsNativeHeight CutMeshEqualityPantsNativeRefinement
open CutMeshEqualityPantsRefinedCutIncidence CutMeshEqualityPantsRefinedCWStrata
open CutMeshEqualityPantsRefinedCWCells CutMeshEqualityPantsRefinedSimplexSides
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCWInputs
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}
variable {P : MarkedPolygonFamily A D x} {k : Fin P.core.count} {n : ℕ}

def refinedCellMap (P : MarkedPolygonFamily A D x) (k : Fin P.core.count) (n : ℕ) :
    (d : ℕ) → refinedCellIndex P k n d → PartialEquiv (Fin d → ℝ) (P.core.piece k)
  | 0, v => PartialEquiv.single 0 (refinedCellVertexPoint v)
  | 1, e => (refinedCWEdgeCharacteristic e).map
  | 2, S => (refinedCWFaceCharacteristic S).map
  | _ + 3, e => nomatch e

private theorem cell_eventually_empty (P : MarkedPolygonFamily A D x) (k : Fin P.core.count) (n : ℕ) :
    ∀ᶠ d in atTop, IsEmpty (refinedCellIndex P k n d) := by
  filter_upwards [eventually_ge_atTop 3] with d hd
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm 3 m]
  exact inferInstanceAs (IsEmpty Empty)

private theorem cell_source (d : ℕ) (u : refinedCellIndex P k n d) :
    (refinedCellMap P k n d u).source = ball 0 1 := by
  rcases d with _ | _ | _ | d
  · ext t
    have ht : t = 0 := Subsingleton.elim _ _
    subst t
    simp [refinedCellMap]
  · exact (refinedCWEdgeCharacteristic u).source
  · exact (refinedCWFaceCharacteristic u).source
  · exact u.elim

private theorem cell_continuous_closed (d : ℕ) (u : refinedCellIndex P k n d) :
    ContinuousOn (refinedCellMap P k n d u) (closedBall 0 1) := by
  rcases d with _ | _ | _ | d
  · exact continuousOn_const
  · exact (refinedCWEdgeCharacteristic u).continuous_closed
  · exact (refinedCWFaceCharacteristic u).continuous_closed
  · exact u.elim

private theorem cell_inverse_continuous (d : ℕ) (u : refinedCellIndex P k n d) :
    ContinuousOn (refinedCellMap P k n d u).symm (refinedCellMap P k n d u).target := by
  rcases d with _ | _ | _ | d
  · exact continuousOn_const
  · exact (refinedCWEdgeCharacteristic u).continuous_inverse
  · exact (refinedCWFaceCharacteristic u).continuous_inverse
  · exact u.elim

theorem refinedCellMap_vertex_open (v : refinedCellIndex P k n 0) :
    refinedCellMap P k n 0 v '' ball 0 1 = {refinedCellVertexPoint v} := by
  rw [← cell_source 0 v, (refinedCellMap P k n 0 v).image_source_eq_target] <;> rfl

theorem refinedCellMap_edge_open (e : refinedCellIndex P k n 1) :
    refinedCellMap P k n 1 e '' ball 0 1 = refinedCWEdgeMap e '' positiveWeights :=
  (refinedCWEdgeCharacteristic e).open_image

theorem refinedCellMap_face_open (S : RefinedFace P k n) :
    refinedCellMap P k n 2 S '' ball 0 1 = refinedSimplexMap S '' positiveWeights :=
  (refinedCWFaceCharacteristic S).open_image

private theorem corner_native (S : RefinedFace P k n) (i : Fin 3) :
    (parentPoint S (refinedSimplexChart S (StdSimplex.single i))).val ∈ vertexSet S.2.val := by
  change (refinedSimplexChart S (StdSimplex.single i)).val ∈ vertexSet S.2.val
  rw [refinedSimplexChart_corner]
  fin_cases i
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (mem_insert _ _)
  · exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))

private theorem face_interior_trace (S : RefinedFace P k n) {y : P.core.piece k}
    (hy : y ∈ refinedSimplexMap S '' positiveWeights) :
    y.val ∈ closedFaceMap P S.1.val '' (Subtype.val ⁻¹' interior S.2.val.region) := by
  obtain ⟨t, ht, rfl⟩ := hy
  exact ⟨parentPoint S (refinedSimplexChart S t), (refinedSimplexChart_open S t).mpr ht, rfl⟩

private theorem vertex_edge_disjoint (v : refinedCellIndex P k n 0) (e : refinedCellIndex P k n 1) :
    Disjoint ({refinedCellVertexPoint v} : Set (P.core.piece k)) (refinedCWEdgeMap e '' positiveWeights) := by
  apply Set.disjoint_left.mpr
  intro y hy h
  obtain rfl := mem_singleton_iff.mp hy
  obtain ⟨⟨S, i⟩, hv⟩ := v.property
  let p := refinedSlotRepresentative e
  rw [refinedCWEdgeMap_open_trace, ← refinedSlotRepresentative_trace e] at h
  change v.val ∈ openSlotTrace p.1 p.2 at h
  have hy' : closedFaceMap P S.1.val (parentPoint S (refinedSimplexChart S (StdSimplex.single i)))
      ∈ openSlotTrace p.1 p.2 := by
    change (refinedSimplexMap S (StdSimplex.single i)).val ∈ openSlotTrace p.1 p.2
    change (refinedSimplexMap S (StdSimplex.single i)).val = v.val at hv
    rwa [hv]
  exact cut_vertex_not_mem_refined_open_edge P n p.1.2.property S.2.property
    (cyclicSlot_mem p.1.2.val p.2) _ (corner_native S i) hy'

private theorem vertex_face_disjoint (v : refinedCellIndex P k n 0) (U : RefinedFace P k n) :
    Disjoint ({refinedCellVertexPoint v} : Set (P.core.piece k)) (refinedSimplexMap U '' positiveWeights) := by
  apply Set.disjoint_left.mpr
  intro y hy h
  obtain rfl := mem_singleton_iff.mp hy
  obtain ⟨⟨S, i⟩, hv⟩ := v.property
  have htrace := face_interior_trace U h
  change v.val ∈ closedFaceMap P U.1.val '' (Subtype.val ⁻¹' interior U.2.val.region) at htrace
  have hy' : closedFaceMap P S.1.val (parentPoint S (refinedSimplexChart S (StdSimplex.single i)))
      ∈ closedFaceMap P U.1.val '' (Subtype.val ⁻¹' interior U.2.val.region) := by
    change (refinedSimplexMap S (StdSimplex.single i)).val
      ∈ closedFaceMap P U.1.val '' (Subtype.val ⁻¹' interior U.2.val.region)
    change (refinedSimplexMap S (StdSimplex.single i)).val = v.val at hv
    rwa [hv]
  exact cut_vertex_not_mem_open_refined_face P n U.2.property S.2.property _ (corner_native S i) hy'

private theorem edge_edge_disjoint {e g : refinedCellIndex P k n 1} (hne : e ≠ g) :
    Disjoint (refinedCWEdgeMap e '' positiveWeights) (refinedCWEdgeMap g '' positiveWeights) := by
  rw [refinedCWEdgeMap_open_trace, refinedCWEdgeMap_open_trace]
  apply Set.disjoint_left.mpr
  intro y he hg
  change y.val ∈ e.val at he
  change y.val ∈ g.val at hg
  let p := refinedSlotRepresentative e
  let q := refinedSlotRepresentative g
  have hp : y.val ∈ openSlotTrace p.1 p.2 := by
    change y.val ∈ openSlotTrace (refinedSlotRepresentative e).1 (refinedSlotRepresentative e).2
    rwa [refinedSlotRepresentative_trace e]
  have hq : y.val ∈ openSlotTrace q.1 q.2 := by
    change y.val ∈ openSlotTrace (refinedSlotRepresentative g).1 (refinedSlotRepresentative g).2
    rwa [refinedSlotRepresentative_trace g]
  have hi : (openSlotTrace p.1 p.2 ∩ openSlotTrace q.1 q.2).Nonempty := ⟨y.val, hp, hq⟩
  have h := refined_open_edge_images_eq_of_contact P n p.1.2.property q.1.2.property
    (cyclicSlot_mem p.1.2.val p.2) (cyclicSlot_mem q.1.2.val q.2) hi
  exact hne (Subtype.ext ((refinedSlotRepresentative_trace e).symm.trans
    (h.trans (refinedSlotRepresentative_trace g))))

private theorem face_edge_disjoint (S : RefinedFace P k n) (e : refinedCellIndex P k n 1) :
    Disjoint (refinedSimplexMap S '' positiveWeights) (refinedCWEdgeMap e '' positiveWeights) := by
  rw [refinedCWEdgeMap_open_trace, ← refinedSlotRepresentative_trace e]
  apply Set.disjoint_left.mpr
  intro y hS he
  let p := refinedSlotRepresentative e
  obtain ⟨v, hv, hvy⟩ := he
  exact Set.disjoint_left.mp (cut_open_refined_face_disjoint_closed_edge P n S.2.property p.1.2.property
    (cyclicSlot_mem p.1.2.val p.2)) (face_interior_trace S hS)
    ⟨v, openSpoke_subset_spoke _ _ hv, hvy⟩

private theorem cell_pairwise (P : MarkedPolygonFamily A D x) (k : Fin P.core.count) (n : ℕ) :
    (univ : Set (Σ d, refinedCellIndex P k n d)).PairwiseDisjoint
      (fun p => refinedCellMap P k n p.1 p.2 '' ball 0 1) := by
  rintro ⟨d, i⟩ _ ⟨m, j⟩ _ hne
  change Disjoint (refinedCellMap P k n d i '' ball 0 1) (refinedCellMap P k n m j '' ball 0 1)
  rcases d with _ | _ | _ | d <;> rcases m with _ | _ | _ | m
  all_goals try exact Empty.elim i
  all_goals try exact Empty.elim j
  · rw [refinedCellMap_vertex_open, refinedCellMap_vertex_open]
    apply Set.disjoint_left.mpr
    intro y hi hj
    have he := (mem_singleton_iff.mp hi).symm.trans (mem_singleton_iff.mp hj)
    have hij : i = j := Subtype.ext (congrArg (fun y : P.core.piece k => y.val) he)
    exact hne (congrArg (fun v : refinedCellIndex P k n 0 =>
      (⟨0, v⟩ : Σ d, refinedCellIndex P k n d)) hij)
  · rw [refinedCellMap_vertex_open, refinedCellMap_edge_open]
    exact vertex_edge_disjoint i j
  · change RefinedFace P k n at j
    change Disjoint (refinedCellMap P k n 0 i '' ball 0 1)
      (refinedCellMap P k n 2 j '' ball 0 1)
    rw [refinedCellMap_vertex_open, refinedCellMap_face_open]
    exact vertex_face_disjoint i j
  · rw [refinedCellMap_edge_open, refinedCellMap_vertex_open]
    exact (vertex_edge_disjoint j i).symm
  · rw [refinedCellMap_edge_open, refinedCellMap_edge_open]
    exact edge_edge_disjoint (fun h => hne (congrArg (fun v : refinedCellIndex P k n 1 =>
      (⟨1, v⟩ : Σ d, refinedCellIndex P k n d)) h))
  · change RefinedFace P k n at j
    change Disjoint (refinedCellMap P k n 1 i '' ball 0 1)
      (refinedCellMap P k n 2 j '' ball 0 1)
    rw [refinedCellMap_edge_open, refinedCellMap_face_open]
    exact (face_edge_disjoint j i).symm
  · change RefinedFace P k n at i
    change Disjoint (refinedCellMap P k n 2 i '' ball 0 1)
      (refinedCellMap P k n 0 j '' ball 0 1)
    rw [refinedCellMap_face_open, refinedCellMap_vertex_open]
    exact (vertex_face_disjoint j i).symm
  · change RefinedFace P k n at i
    change Disjoint (refinedCellMap P k n 2 i '' ball 0 1)
      (refinedCellMap P k n 1 j '' ball 0 1)
    rw [refinedCellMap_face_open, refinedCellMap_edge_open]
    exact face_edge_disjoint i j
  · change RefinedFace P k n at i j
    change Disjoint (refinedCellMap P k n 2 i '' ball 0 1)
      (refinedCellMap P k n 2 j '' ball 0 1)
    rw [refinedCellMap_face_open, refinedCellMap_face_open, refinedSimplexMap_open_image,
      refinedSimplexMap_open_image]
    exact refinedFace_open_disjoint P k n (fun h => hne (congrArg (fun v : refinedCellIndex P k n 2 =>
      (⟨2, v⟩ : Σ d, refinedCellIndex P k n d)) h))

private theorem refinedCellMap_vertex_closed (v : refinedCellIndex P k n 0) :
    refinedCellMap P k n 0 v '' closedBall 0 1 = {refinedCellVertexPoint v} := by
  ext y
  constructor
  · rintro ⟨t, _, rfl⟩
    exact mem_singleton _
  · intro hy
    exact ⟨0, by simp, (mem_singleton_iff.mp hy).symm⟩

private theorem cell_boundary (d : ℕ) (u : refinedCellIndex P k n d) :
    MapsTo (refinedCellMap P k n d u) (sphere 0 1)
      (⋃ (j < d) (v : refinedCellIndex P k n j), refinedCellMap P k n j v '' closedBall 0 1) := by
  rcases d with _ | _ | _ | d
  · simp [sphere_eq_empty_of_subsingleton]
  · intro t ht
    have h := (refinedCWEdgeCharacteristic u).boundary_image.le
      (mem_image_of_mem (refinedCWEdgeCharacteristic u).map ht)
    obtain ⟨z, hz, he⟩ := h
    rcases edge_positive_or_vertex z with h | ⟨j, rfl⟩
    · exact (hz h).elim
    · let p := refinedSlotRepresentative u
      let a := refinedSimplexMap p.1 (StdSimplex.single (sideCorner p.2 j))
      let v : refinedCellIndex P k n 0 := ⟨a.val, mem_range_self (p.1, sideCorner p.2 j)⟩
      refine mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨by omega, mem_iUnion.mpr ⟨v, ?_⟩⟩⟩
      rw [refinedCellMap_vertex_closed]
      exact mem_singleton_iff.mpr (he.symm.trans ((refinedSlotMap_vertex p.1 p.2 j).trans (Subtype.ext rfl)))
  · change RefinedFace P k n at u
    change MapsTo (refinedCellMap P k n 2 u) (sphere 0 1)
      (⋃ (j < 2) (v : refinedCellIndex P k n j), refinedCellMap P k n j v '' closedBall 0 1)
    intro t ht
    have hrim := (refinedCWFaceCharacteristic u).boundary_image.le
      (mem_image_of_mem (refinedCWFaceCharacteristic u).map ht)
    obtain ⟨i, hi⟩ := mem_iUnion.mp ((refinedSimplexMap_rim_slots u).le hrim)
    refine mem_iUnion.mpr ⟨1, mem_iUnion.mpr ⟨by omega, mem_iUnion.mpr ⟨refinedSlotLabel u i, ?_⟩⟩⟩
    change refinedCellMap P k n 2 u t ∈ (refinedCWEdgeCharacteristic (refinedSlotLabel u i)).map '' closedBall 0 1
    exact (refinedCWEdgeCharacteristic (refinedSlotLabel u i)).closed_image.symm.le
      ((refinedCWEdgeMap_slot_range u i).symm.le hi)
  · exact u.elim

private theorem cell_cover (P : MarkedPolygonFamily A D x) (k : Fin P.core.count) (n : ℕ) :
    (⋃ (d : ℕ) (u : refinedCellIndex P k n d), refinedCellMap P k n d u '' closedBall 0 1) = univ := by
  apply eq_univ_iff_forall.mpr
  intro y
  have h : y ∈ ⋃ S : RefinedFace P k n, range (refinedFaceMap S) :=
    (refinedFaces_cover_piece P k n).symm.le (mem_univ _)
  obtain ⟨S, hS⟩ := mem_iUnion.mp h
  refine mem_iUnion.mpr ⟨2, mem_iUnion.mpr ⟨S, ?_⟩⟩
  change y ∈ (refinedCWFaceCharacteristic S).map '' closedBall 0 1
  exact (refinedCWFaceCharacteristic S).closed_image.symm.le
    ((refinedSimplexMap_range S).symm.le hS)

/-- A finite CW complex on the actual compact cut, with cells from the
common-depth refined native fan. -/
@[no_expose] def realizedRefinedPieceCW (P : MarkedPolygonFamily A D x) (k : Fin P.core.count)
    (n : ℕ) : PieceCW P.core k := by
  let K := CWComplex.mkFinite univ (refinedCellIndex P k n) (refinedCellMap P k n)
    (cell_eventually_empty P k n) (refinedCellIndex_finite P k n)
    (fun d i => cell_source d i) (fun d i => cell_continuous_closed d i)
    (fun d i => cell_inverse_continuous d i)
    (cell_pairwise P k n) (fun d i => cell_boundary d i) (cell_cover P k n)
  exact ⟨K, refinedCellIndex_finite P k n, fun _ => inferInstanceAs (IsEmpty Empty)⟩

theorem realizedRefinedPieceCW_cell (P : MarkedPolygonFamily A D x) (k : Fin P.core.count)
    (n d : ℕ) : (realizedRefinedPieceCW P k n).complex.cell d = refinedCellIndex P k n d := by
  rfl

theorem realizedRefinedPieceCW_map (P : MarkedPolygonFamily A D x) (k : Fin P.core.count)
    (n d : ℕ) (i : (realizedRefinedPieceCW P k n).complex.cell d) :
    (realizedRefinedPieceCW P k n).complex.map d i =
      refinedCellMap P k n d (cast (realizedRefinedPieceCW_cell P k n d) i) := by
  rfl

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedCWRealization
