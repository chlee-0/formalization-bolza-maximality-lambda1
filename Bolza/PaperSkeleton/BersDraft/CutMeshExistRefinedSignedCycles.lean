/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedCuffCircle
import Bolza.PaperSkeleton.BersDraft.CutMeshExistPeriodGaps
import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedSignedCycles

open Set Topology Model Geodesics
open CutMeshPolygonMarks CutMeshExistCircleSubdivision CutMeshExistPeriodMarks CutMeshExistPeriodGaps
open CutMeshExistRefinedCuffArcs CutMeshExistRefinedCuffDisjoint
open CutMeshExistRefinedCuffTopology CutMeshExistRefinedCuffCircle
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyTruncation
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {o : ℍ}
variable {P : MarkedPolygonFamily A D o} {a : Fin 3 × Bool} {n : ℕ}

def cutEnds (e : RefinedCuffEdge P a n) : Sym2 X.carrier :=
  s(subedgeMap e (startPoint e), subedgeMap e (endPoint e))

/-- The signed boundary cycle of native descendants at a common depth,
with vertices in the cut and one edge label per refined cuff subedge. -/
structure RefinedSignedBoundaryCycle (P : MarkedPolygonFamily A D o) (a : Fin 3 × Bool) (n : ℕ) where
  length : ℕ
  vertex : Fin (length + 1) ≃ refinedCuffVertices P a n
  edge : Fin (length + 1) ≃ RefinedCuffEdge P a n
  along : ∀ i : Fin length, cutEnds (edge i.castSucc) = s((vertex i.castSucc).val, (vertex i.succ).val)
  close : cutEnds (edge (Fin.last length)) = s((vertex (Fin.last length)).val, (vertex 0).val)
  trace : (⋃ i, closedCuffSubedge (edge i)) = boundary D a

private theorem exists_edgeOrder (M : PeriodMarks (refinedCuffMarks P a n)) :
    ∃ e : Fin (M.length + 1) ≃ RefinedCuffEdge P a n, ∀ i, refinedCuffArc (e i) = gap M i := by
  have hf (i : Fin (M.length + 1)) : ∃ e : RefinedCuffEdge P a n, refinedCuffArc e = gap M i := by
    obtain ⟨θ, hθ⟩ := gap_nonempty M i
    have hmark := (iUnion_gap M).le (mem_iUnion.mpr ⟨i, hθ⟩)
    obtain ⟨e, he⟩ := mem_iUnion.mp ((iUnion_refinedCuffArc P a n).symm.le hmark)
    exact ⟨e, (refinedCuffArc_eq_component e he).trans (gap_eq_component M i hθ).symm⟩
  choose f h using hf
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, h⟩
  · intro i j he
    by_contra hne
    obtain ⟨θ, hθ⟩ := gap_nonempty M i
    have hEq : gap M i = gap M j :=
      (h i).symm.trans ((congrArg (fun e => refinedCuffArc e) he).trans (h j))
    exact Set.disjoint_left.mp (gaps_pairwise_disjoint M hne) hθ (hEq.le hθ)
  · intro e
    obtain ⟨θ, hθ⟩ := refinedCuffArc_nonempty e
    have hmark := (iUnion_refinedCuffArc P a n).le (mem_iUnion.mpr ⟨e, hθ⟩)
    obtain ⟨i, hi⟩ := mem_iUnion.mp ((iUnion_gap M).symm.le hmark)
    have hfi : θ ∈ refinedCuffArc (f i) := (h i).symm.le hi
    refine ⟨i, ?_⟩
    by_contra hne
    have hop : boundaryMap D a θ ∈ openCuffSubedge e := hθ
    exact Set.disjoint_left.mp (openCuffSubedge_disjoint_other_closed hne) hfi
      (image_subset_range (subedgeMap e) _ hop)

private theorem exists_vertexOrder (M : PeriodMarks (refinedCuffMarks P a n)) :
    ∃ v : Fin (M.length + 1) ≃ refinedCuffVertices P a n,
      ∀ i, (v i).val = boundaryMap D a (M.point i : UnitAddCircle) := by
  let point (i : Fin (M.length + 1)) : refinedCuffVertices P a n :=
    ⟨boundaryMap D a (M.point i : UnitAddCircle), M.point_mem i⟩
  have hb : Function.Bijective point := by
    constructor
    · intro i j hij
      have hval : boundaryMap D a (M.point i : UnitAddCircle) =
          boundaryMap D a (M.point j : UnitAddCircle) :=
        congrArg (fun z : refinedCuffVertices P a n => z.val) hij
      have he := (boundaryMap_closedEmbedding D a).injective hval
      exact M.strictMono_point.injective
        ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (M.inPeriod i) (M.inPeriod j)).mp he)
    · rintro ⟨y, hy⟩
      obtain ⟨θ, rfl⟩ := refinedCuffVertices_subset_boundary P a n hy
      have hθ : θ ∈ refinedCuffMarks P a n := hy
      obtain ⟨i, hi⟩ := M.covers.symm.le hθ
      exact ⟨i, Subtype.ext (congrArg (boundaryMap D a) hi)⟩
  exact ⟨Equiv.ofBijective point hb, fun _ => rfl⟩

private theorem ends_eq_of_same_arcs {Y : Type} {O E F : Set Y}
    (h : O ∪ E = O ∪ F) (he : Disjoint O E) (hf : Disjoint O F) : E = F := by
  apply le_antisymm
  · intro y hy
    exact (h.le (Or.inr hy)).resolve_left (fun ho => Set.disjoint_left.mp he ho hy)
  · intro y hy
    exact (h.symm.le (Or.inr hy)).resolve_left (fun ho => Set.disjoint_left.mp hf ho hy)

private theorem subedge_ends_eq_gap_ends (M : PeriodMarks (refinedCuffMarks P a n))
    (i : Fin (M.length + 1)) (e : RefinedCuffEdge P a n) (he : refinedCuffArc e = gap M i) :
    cutEnds e = s(boundaryMap D a (M.cuts i.castSucc : UnitAddCircle),
      boundaryMap D a (M.cuts i.succ : UnitAddCircle)) := by
  let f (t : ℝ) := boundaryMap D a (t : UnitAddCircle)
  have hOpen : openCuffSubedge e = f '' Ioo (M.cuts i.castSucc) (M.cuts i.succ) := by
    rw [← refinedCuffArc_image e, he, gap, image_image] <;> rfl
  have hClosed : closedCuffSubedge e = f '' Icc (M.cuts i.castSucc) (M.cuts i.succ) := by
    rw [← refinedCuffArc_closure_image e, he, gap_closure_eq, image_image] <;> rfl
  have hlt : M.cuts i.castSucc < M.cuts i.succ := M.cuts_strictMono Fin.castSucc_lt_succ
  rw [← Ioo_union_both hlt.le, image_union, image_pair, ← hOpen, closedCuffSubedge_eq_union] at hClosed
  obtain ⟨hl, hr⟩ := gap_ends_mem_marks M i
  have hl' : f (M.cuts i.castSucc) ∈ refinedCuffVertices P a n := hl
  have hr' : f (M.cuts i.succ) ∈ refinedCuffVertices P a n := hr
  apply Sym2.eq_iff.mpr
  apply Set.pair_eq_pair_iff.mp
  exact ends_eq_of_same_arcs hClosed (openCuffSubedge_disjoint_own_ends e)
    ((openCuffSubedge_disjoint_vertices e).mono_right (pair_subset hl' hr'))

/-- At every common subdivision depth the actual signed cuff has its
cyclic order of descendant edges and endpoint classes. -/
theorem exists_refinedSignedBoundaryCycle (P : MarkedPolygonFamily A D o) (a : Fin 3 × Bool) (n : ℕ) :
    Nonempty (RefinedSignedBoundaryCycle P a n) := by
  obtain ⟨M⟩ := exists_periodMarks (refinedCuffMarks_finite P a n) (refinedCuffMarks_nonempty P a n)
  obtain ⟨e, he⟩ := exists_edgeOrder M
  obtain ⟨v, hv⟩ := exists_vertexOrder M
  have hEnds (i : Fin (M.length + 1)) :
      cutEnds (e i) = s(boundaryMap D a (M.cuts i.castSucc : UnitAddCircle),
        boundaryMap D a (M.cuts i.succ : UnitAddCircle)) :=
    subedge_ends_eq_gap_ends M i (e i) (he i)
  refine ⟨⟨M.length, v, e, ?_, ?_, ?_⟩⟩
  · intro i
    have hs : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
    simpa only [hs, PeriodMarks.cuts, Fin.snoc_castSucc, hv] using hEnds i.castSucc
  · have h := hEnds (Fin.last M.length)
    rw [Fin.succ_last, PeriodMarks.cuts_last, PeriodMarks.cuts, Fin.snoc_castSucc,
      AddCircle.coe_add_period, ← M.first] at h
    simpa only [hv] using h
  · exact (e.surjective.iUnion_comp closedCuffSubedge).trans (closedCuffSubedges_cover P a n)

end Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedSignedCycles
