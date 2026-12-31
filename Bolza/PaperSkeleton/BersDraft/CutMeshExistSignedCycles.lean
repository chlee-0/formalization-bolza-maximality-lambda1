/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistCircleSubdivision
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistPeriodGaps
import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistSignedCycles

open Set Topology Model Geodesics
open CutMeshExistBoundaryStrata CutMeshExistCircleSubdivision CutMeshExistCorners
open CutMeshExistPeriodMarks CutMeshExistPeriodGaps CutMeshExistSlotClosure
open CutMeshPolygonMarks CutMeshRadialSlotImages
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyTruncation
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

/-- A cycle of actual vertices and actual base slots, before numbering
all vertices and edges of the mesh by finite ordinals. -/
structure SignedBoundaryCycle (P : MarkedPolygonFamily A D x) (a : Fin 3 × Bool) where
  length : ℕ
  vertex : Fin (length + 1) ≃ cuffVertices P a
  base : Fin (length + 1) ≃ CuffBase P a
  along : ∀ i : Fin length,
    s(cornerImage P (base i.castSucc).val 1, cornerImage P (base i.castSucc).val 2) =
      s((vertex i.castSucc).val, (vertex i.succ).val)
  close : s(cornerImage P (base (Fin.last length)).val 1, cornerImage P (base (Fin.last length)).val 2) =
    s((vertex (Fin.last length)).val, (vertex 0).val)
  trace : (⋃ i, closedSlotImage P (base i).val 1) = boundary D a

private theorem exists_baseOrder (P : MarkedPolygonFamily A D x) (a : Fin 3 × Bool)
    (M : PeriodMarks (cuffMarks P a)) :
    ∃ e : Fin (M.length + 1) ≃ CuffBase P a, ∀ i, cuffArc P a (e i) = gap M i := by
  have hf (i : Fin (M.length + 1)) : ∃ q : CuffBase P a, cuffArc P a q = gap M i := by
    obtain ⟨y, hy⟩ := gap_nonempty M i
    have hC : y ∈ (cuffMarks P a)ᶜ := (iUnion_gap M) ▸ mem_iUnion.mpr ⟨i, hy⟩
    rw [← iUnion_cuffArc P a] at hC
    obtain ⟨q, hq⟩ := mem_iUnion.mp hC
    exact ⟨q, (cuffArc_eq_component P a q hq).trans (gap_eq_component M i hy).symm⟩
  choose f h using hf
  have hfI : Function.Injective f := by
    intro i j he
    by_contra hn
    obtain ⟨y, hi⟩ := gap_nonempty M i
    have hj : y ∈ gap M j :=
      (h j) ▸ (show y ∈ cuffArc P a (f j) from he ▸ ((h i).symm ▸ hi))
    exact Set.disjoint_left.mp (gaps_pairwise_disjoint M hn) hi hj
  have hfS : Function.Surjective f := by
    intro q
    obtain ⟨y, hy⟩ := cuffArc_nonempty P a q
    have hC : y ∈ (cuffMarks P a)ᶜ := (iUnion_cuffArc P a) ▸ mem_iUnion.mpr ⟨q, hy⟩
    rw [← iUnion_gap M] at hC
    obtain ⟨i, hi⟩ := mem_iUnion.mp hC
    refine ⟨i, ?_⟩
    by_contra hn
    exact Set.disjoint_left.mp (cuffArcs_pairwise_disjoint P a hn) ((h i).symm ▸ hi) hy
  exact ⟨Equiv.ofBijective f ⟨hfI, hfS⟩, h⟩

private theorem exists_vertexOrder (P : MarkedPolygonFamily A D x) (a : Fin 3 × Bool)
    (M : PeriodMarks (cuffMarks P a)) :
    ∃ v : Fin (M.length + 1) ≃ cuffVertices P a,
      ∀ i, (v i).val = boundaryMap D a (M.point i : UnitAddCircle) := by
  let point (i : Fin (M.length + 1)) : cuffVertices P a :=
    ⟨boundaryMap D a (M.point i : UnitAddCircle), M.point_mem i⟩
  have hb : Function.Bijective point := by
    constructor
    · intro i j hij
      have hval : boundaryMap D a (M.point i : UnitAddCircle) =
          boundaryMap D a (M.point j : UnitAddCircle) :=
        congrArg (fun u : cuffVertices P a => u.val) hij
      have he : (M.point i : UnitAddCircle) = (M.point j : UnitAddCircle) :=
        (boundaryMap_closedEmbedding D a).injective hval
      exact M.strictMono_point.injective
        ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (M.inPeriod i) (M.inPeriod j)).mp he)
    · rintro ⟨y, hy⟩
      obtain ⟨θ, rfl⟩ := hy.2
      have hθ : θ ∈ cuffMarks P a := hy
      rw [← M.covers] at hθ
      obtain ⟨i, hi⟩ := hθ
      exact ⟨i, Subtype.ext (congrArg (boundaryMap D a) hi)⟩
  exact ⟨Equiv.ofBijective point hb, fun _ => rfl⟩

private theorem closed_eq_gap_interval (P : MarkedPolygonFamily A D x) (a : Fin 3 × Bool)
    (M : PeriodMarks (cuffMarks P a)) (i : Fin (M.length + 1)) (q : CuffBase P a)
    (h : cuffArc P a q = gap M i) :
    closedSlotImage P q.val 1 = (fun t : ℝ => boundaryMap D a (t : UnitAddCircle)) ''
      Icc (M.cuts i.castSucc) (M.cuts i.succ) := by
  rw [← cuffArc_closure_image P a q, h, gap_closure_eq M i, image_image] <;> rfl

private theorem image_Icc_eq_open_union_ends {Y : Type*} (f : ℝ → Y)
    {l r : ℝ} (h : l ≤ r) : f '' Icc l r = f '' Ioo l r ∪ {f l, f r} := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    by_cases hl : t = l
    · exact Or.inr (mem_insert_iff.mpr (Or.inl (congrArg f hl)))
    by_cases hr : t = r
    · exact Or.inr (mem_insert_of_mem _ (mem_singleton_iff.mpr (congrArg f hr)))
    · exact Or.inl ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm hl), lt_of_le_of_ne ht.2 hr⟩, rfl⟩
  · rintro (⟨t, ht, rfl⟩ | ht)
    · exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
    · simp only [mem_insert_iff, mem_singleton_iff] at ht
      rcases ht with rfl | rfl
      · exact ⟨l, ⟨le_rfl, h⟩, rfl⟩
      · exact ⟨r, ⟨h, le_rfl⟩, rfl⟩

private theorem eq_ends_of_same_closed_open {Y : Type*} {O E F : Set Y}
    (h : O ∪ E = O ∪ F) (he : Disjoint O E) (hf : Disjoint O F) : E = F := by
  apply Subset.antisymm
  · intro y hy
    have h' : y ∈ O ∪ F := h ▸ (show y ∈ O ∪ E from Or.inr hy)
    exact h'.resolve_left (fun ho => Set.disjoint_left.mp he ho hy)
  · intro y hy
    have h' : y ∈ O ∪ E := h.symm ▸ (show y ∈ O ∪ F from Or.inr hy)
    exact h'.resolve_left (fun ho => Set.disjoint_left.mp hf ho hy)

private theorem base_ends_eq_gap_ends (P : MarkedPolygonFamily A D x) (a : Fin 3 × Bool)
    (M : PeriodMarks (cuffMarks P a)) (i : Fin (M.length + 1)) (q : CuffBase P a)
    (h : cuffArc P a q = gap M i) :
    s(cornerImage P q.val 1, cornerImage P q.val 2) =
      s(boundaryMap D a (M.cuts i.castSucc : UnitAddCircle),
        boundaryMap D a (M.cuts i.succ : UnitAddCircle)) := by
  let f (t : ℝ) := boundaryMap D a (t : UnitAddCircle)
  have hOpen : openSlotImage P q.val 1 = f '' Ioo (M.cuts i.castSucc) (M.cuts i.succ) := by
    rw [← cuffArc_image P a q, h, gap, image_image] <;> rfl
  have hClosed : closedSlotImage P q.val 1 = f '' Icc (M.cuts i.castSucc) (M.cuts i.succ) :=
    closed_eq_gap_interval P a M i q h
  have hlt : M.cuts i.castSucc < M.cuts i.succ := M.cuts_strictMono Fin.castSucc_lt_succ
  rw [image_Icc_eq_open_union_ends f hlt.le,
    ← hOpen, closedSlotImage_eq_union] at hClosed
  have hV := openSlot_disjoint_cutVertices P q.val 1
  apply Sym2.eq_iff.mpr
  apply Set.pair_eq_pair_iff.mp
  apply eq_ends_of_same_closed_open hClosed
  · exact hV.mono_right (pair_subset (cuffBase_first_mem_vertices P q).1
      (cuffBase_last_mem_vertices P q).1)
  · obtain ⟨hl, hr⟩ := gap_ends_mem_marks M i
    exact hV.mono_right (pair_subset (show f (M.cuts i.castSucc) ∈ cuffVertices P a from hl).1
      (show f (M.cuts i.succ) ∈ cuffVertices P a from hr).1)

theorem exists_signedBoundaryCycle (P : MarkedPolygonFamily A D x) (a : Fin 3 × Bool) :
    Nonempty (SignedBoundaryCycle P a) := by
  obtain ⟨M⟩ := exists_periodMarks (cuffMarks_finite P a) (cuffMarks_nonempty P a)
  obtain ⟨e, he⟩ := exists_baseOrder P a M
  obtain ⟨v, hv⟩ := exists_vertexOrder P a M
  have hEnds (i : Fin (M.length + 1)) :
      s(cornerImage P (e i).val 1, cornerImage P (e i).val 2) =
        s(boundaryMap D a (M.cuts i.castSucc : UnitAddCircle),
          boundaryMap D a (M.cuts i.succ : UnitAddCircle)) :=
    base_ends_eq_gap_ends P a M i (e i) (he i)
  refine ⟨⟨M.length, v, e, ?_, ?_, ?_⟩⟩
  · intro i
    have hs : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
    simpa only [hs, PeriodMarks.cuts, Fin.snoc_castSucc, hv] using hEnds i.castSucc
  · have h := hEnds (Fin.last M.length)
    rw [Fin.succ_last, PeriodMarks.cuts_last, PeriodMarks.cuts, Fin.snoc_castSucc,
      AddCircle.coe_add_period, ← M.first] at h
    simpa only [hv] using h
  · apply le_antisymm (iUnion_subset fun i => cuffBase_closed_subset_boundary P (e i))
    intro y hy
    rw [boundary_eq_vertices_union_bases P a] at hy
    rcases hy with h | h
    · obtain ⟨i, hi⟩ := v.surjective ⟨y, h⟩
      have hval : (v i).val = y := congrArg (fun u : cuffVertices P a => u.val) hi
      have hEq : boundaryMap D a (M.cuts i.castSucc : UnitAddCircle) = y := by
        rw [PeriodMarks.cuts, Fin.snoc_castSucc, ← hv, hval]
      apply mem_iUnion.mpr
      refine ⟨i, ?_⟩
      change y ∈ closedSlotImage P (e i).val 1
      rw [closed_eq_gap_interval P a M i (e i) (he i)]
      have hlt : M.cuts i.castSucc < M.cuts i.succ := M.cuts_strictMono Fin.castSucc_lt_succ
      exact ⟨M.cuts i.castSucc, ⟨le_rfl, hlt.le⟩, hEq⟩
    · obtain ⟨q, hq⟩ := mem_iUnion.mp h
      obtain ⟨i, rfl⟩ := e.surjective q
      exact mem_iUnion.mpr ⟨i, (closure_openSlotImage _ _ _) ▸ subset_closure hq⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistSignedCycles
