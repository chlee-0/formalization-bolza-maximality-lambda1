/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinementSupportingEdge
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSlotRefinement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinementSlotExact

open Set Model Geodesics
open ThinPartFanMeasure ThinPartFanTriangles ThinPartTriangleSquare
open ThinPartTriangleDirections (determinant_cyclic)
open HyperellipticMidpoint
open CutMeshPolygonMarks CutMeshClosedFan CutMeshFanCoverage CutMeshFaceSlots
open CutTopologyCuffAxes CutTopologyCuffCylinder
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsNativeEdgeRefinement
open CutMeshEqualityPantsNativeRefinementBoundary CutMeshEqualityPantsNativeFineFan
open CutMeshEqualityPantsNativeSlotRefinement
open CutMeshExistRefinementHeight CutMeshExistRefinementSupportingEdge
open scoped UpperHalfPlane

private theorem edgePairs_extend {p q u v : ℍ} (n : ℕ)
    (h : s(u,v) ∈ edgePairs 1 p q) : edgePairs n u v ⊆ edgePairs (n + 1) p q := by
  change s(u,v) ∈ ({s(p, midpoint p q)} : Set (Sym2 ℍ)) ∪ {s(midpoint p q,q)} at h
  intro w hw
  change w ∈ edgePairs n p (midpoint p q) ∪ edgePairs n (midpoint p q) q
  rcases h with h | h
  · left
    rcases Sym2.eq_iff.mp (mem_singleton_iff.mp h) with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · simpa only [hu, hv] using hw
    · rw [hu, hv, edgePairs_comm n (midpoint p q) p] at hw
      exact hw
  · right
    rcases Sym2.eq_iff.mp (mem_singleton_iff.mp h) with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · simpa only [hu, hv] using hw
    · rw [hu, hv, edgePairs_comm n q (midpoint p q)] at hw
      exact hw

theorem descendant_supporting_edge (n : ℕ) {T S : NativeTriangle} {u v a b : ℍ} {d : ℝ}
    (h : Supports (height u v d) T) (hS : S ∈ T.descendants n)
    (he : s(a,b) ∈ triangleEdges S) (ha : height u v d a = 0) (hb : height u v d b = 0) :
    ∃ p q, s(p,q) ∈ triangleEdges T ∧ height u v d p = 0 ∧ height u v d q = 0 ∧
      s(a,b) ∈ edgePairs n p q := by
  induction n generalizing T with
  | zero =>
    have hST : S = T := mem_singleton_iff.mp hS
    exact ⟨a, b, hST ▸ he, ha, hb, mem_singleton _⟩
  | succ n ih =>
    obtain ⟨i, hi⟩ := mem_iUnion.mp hS
    obtain ⟨p, q, hep, hp, hq, hab⟩ := ih (supports_child h i) hi
    obtain ⟨r, s, hrs, hr, hs, hpq⟩ := child_supporting_edge h i hep hp hq
    exact ⟨r, s, hrs, hr, hs, edgePairs_extend n hpq hab⟩

theorem supporting_edges_unique {f : ℍ → ℝ} {T : NativeTriangle} {a b p q : ℍ}
    (h : Supports f T) (he : s(a,b) ∈ triangleEdges T) (he' : s(p,q) ∈ triangleEdges T)
    (ha : f a = 0) (hb : f b = 0) (hp : f p = 0) (hq : f q = 0) : s(a,b) = s(p,q) := by
  obtain ⟨_, _, _, hne⟩ := h
  simp only [triangleEdges, mem_insert_iff, mem_singleton_iff] at he he'
  rcases he with e | e | e <;> rcases he' with e' | e' | e'
  all_goals first
    | exact e.trans e'.symm
    | obtain ⟨h₁, h₂⟩ := zero_of_pair_eq ha hb e
      obtain ⟨h₃, h₄⟩ := zero_of_pair_eq hp hq e'
      exact (hne ⟨by assumption, by assumption, by assumption⟩).elim

private theorem height_on_endpoints (p q : ℍ) (d : ℝ) :
    height p q d p = 0 ∧ height p q d q = 0 := by
  constructor <;> unfold height determinant <;> ring

private theorem height_on_spoke {p q w : ℍ} (d : ℝ) (hw : w ∈ spoke p q) :
    height p q d w = 0 := by
  obtain ⟨t, _, _, ht⟩ := hw
  obtain ⟨hp, hq⟩ := height_on_endpoints p q d
  rw [height_segment_formula p q d ht, hp, hq, mul_zero, mul_zero, add_zero]

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {o : ℍ}

private theorem fan_slot_supports (P : MarkedPolygonFamily A D o) (q : FanFace P) (i : Fin 3) :
    let T := fanTriangle P q
    let d := determinant T.x T.y T.z
    let p := faceCorner P q i
    let r := faceCorner P q (i + 1)
    Supports (height p r d) T ∧ s(p,r) ∈ triangleEdges T := by
  let T := fanTriangle P q
  let d := determinant T.x T.y T.z
  have hd : d ≠ 0 := fanTriangle_determinant_ne P q.1 q.2
  have hpos : 0 < d * d := mul_self_pos.mpr hd
  have h₀ : height T.x T.y d T.z = d * d := rfl
  have h₁ : height T.y T.z d T.x = d * d := by
    unfold height
    rw [determinant_cyclic]
  have h₂ : height T.z T.x d T.y = d * d := by
    unfold height
    rw [determinant_cyclic T.y T.z T.x, determinant_cyclic T.x T.y T.z]
  change Supports (height (faceCorner P q i) (faceCorner P q (i + 1)) d) T ∧
    s(faceCorner P q i, faceCorner P q (i + 1)) ∈ triangleEdges T
  fin_cases i
  · change Supports (height T.x T.y d) T ∧ s(T.x,T.y) ∈ triangleEdges T
    obtain ⟨hx, hy⟩ := height_on_endpoints T.x T.y d
    refine ⟨⟨le_of_eq hx.symm, le_of_eq hy.symm, ?_, fun hc => hpos.ne' ?_⟩, mem_insert _ _⟩
    · rw [h₀]; exact hpos.le
    · exact h₀.symm.trans hc.2.2
  · change Supports (height T.y T.z d) T ∧ s(T.y,T.z) ∈ triangleEdges T
    obtain ⟨hy, hz⟩ := height_on_endpoints T.y T.z d
    refine ⟨⟨?_, le_of_eq hy.symm, le_of_eq hz.symm, fun hc => hpos.ne' ?_⟩,
      mem_insert_of_mem _ (mem_insert _ _)⟩
    · rw [h₁]; exact hpos.le
    · exact h₁.symm.trans hc.1
  · change Supports (height T.z T.x d) T ∧ s(T.z,T.x) ∈ triangleEdges T
    obtain ⟨hz, hx⟩ := height_on_endpoints T.z T.x d
    refine ⟨⟨le_of_eq hx.symm, ?_, le_of_eq hz.symm, fun hc => hpos.ne' ?_⟩,
      mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))⟩
    · rw [h₂]; exact hpos.le
    · exact h₂.symm.trans hc.2.1

/-- A descendant edge with both endpoints on an original slot is one of
that slot's prescribed subedges. -/
theorem descendant_edge_on_slot (P : MarkedPolygonFamily A D o) (q : FanFace P)
    (i : Fin 3) (n : ℕ) {S : NativeTriangle} {a b : ℍ}
    (hS : S ∈ (fanTriangle P q).descendants n) (he : s(a,b) ∈ triangleEdges S)
    (ha : a ∈ faceSlot P q i) (hb : b ∈ faceSlot P q i) :
    s(a,b) ∈ edgePairs n (faceCorner P q i) (faceCorner P q (i + 1)) := by
  let T := fanTriangle P q
  let d := determinant T.x T.y T.z
  let p := faceCorner P q i
  let r := faceCorner P q (i + 1)
  change s(a,b) ∈ edgePairs n p r
  have ⟨hs, hpr⟩ : Supports (height p r d) T ∧ s(p,r) ∈ triangleEdges T := fan_slot_supports P q i
  obtain ⟨a', b', hab', ha', hb', hpair⟩ :=
    descendant_supporting_edge n hs hS he (height_on_spoke d ha) (height_on_spoke d hb)
  obtain ⟨hp, hr⟩ := height_on_endpoints p r d
  have hsame := supporting_edges_unique hs hab' hpr ha' hb' hp hr
  rcases Sym2.eq_iff.mp hsame with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · simpa only [h₁, h₂] using hpair
  · rw [edgePairs_comm n p r]
    simpa only [h₁, h₂] using hpair

/-- The original slot carries exactly its prescribed subedges at every common depth. -/
theorem refined_slot_iff_descendant_edges (P : MarkedPolygonFamily A D o)
    (q : FanFace P) (i : Fin 3) (n : ℕ) (a b : ℍ) :
    s(a,b) ∈ edgePairs n (faceCorner P q i) (faceCorner P q (i + 1)) ↔
      a ∈ faceSlot P q i ∧ b ∈ faceSlot P q i ∧
        ∃ S ∈ (fanTriangle P q).descendants n, s(a,b) ∈ triangleEdges S := by
  constructor
  · intro h
    have hh (w : ℍ) (hw : w ∈ spoke a b) : w ∈ faceSlot P q i := by
      change w ∈ spoke (faceCorner P q i) (faceCorner P q (i + 1))
      rw [← edgePairs_cover n]
      exact ⟨a, b, h, hw⟩
    exact ⟨hh a ((spoke_mem_iff _ _ _).mpr (left_mem_segment ℝ _ _)),
      hh b ((spoke_mem_iff _ _ _).mpr (right_mem_segment ℝ _ _)),
      refined_fan_slot_is_descendant_edge P q i n h⟩
  · rintro ⟨ha, hb, S, hS, hE⟩
    exact descendant_edge_on_slot P q i n hS hE ha hb

end Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinementSlotExact
