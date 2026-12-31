/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalPeriodGapPaths
public import Bolza.CutMeshPlanarNormalChamberFrontierCircle
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalFrontierSubdivision

open Set
open PaperSkeleton.BersDraft.CutMeshExistPeriodMarks
open PaperSkeleton.BersDraft.CutMeshExistPeriodGaps
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalPeriodGapPaths CutMeshPlanarNormalChamberFrontierCircle

/-- A finite cyclic subdivision of a frontier. Each closed arc retains
its two marked endpoints and its open part meets no mark. -/
structure FrontierSubdivision (S : Set ℂ) where
  length : ℕ
  positive : 0 < length
  mark : Fin (length + 1) → ℂ
  mark_injective : Function.Injective mark
  arc : ∀ i, Path (mark i) (mark (finRotate (length + 1) i))
  arc_injective : ∀ i, Function.Injective (arc i)
  cover : (⋃ i, range (arc i)) = frontier S
  open_avoids_marks : ∀ i, Disjoint (arc i '' Ioo (0 : unitInterval) 1) (range mark)
  open_disjoint : Pairwise (fun i j =>
    Disjoint (arc i '' Ioo (0 : unitInterval) 1) (arc j '' Ioo (0 : unitInterval) 1))

private theorem marks_length_pos {S : Set UnitAddCircle} (M : PeriodMarks S)
    {a b : UnitAddCircle} (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) : 0 < M.length := by
  rw [← M.covers] at ha hb
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  by_contra! h
  have hij : i = j := Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)
  exact hne (congrArg (fun k => (M.point k : UnitAddCircle)) hij)

private theorem exists_subdivision_from_circle {S : Set ℂ} {T : Set UnitAddCircle}
    (f : UnitAddCircle → ℂ) (hf : Continuous f) (hi : Function.Injective f)
    (hr : range f = frontier S) (M : PeriodMarks T) (hM : 0 < M.length) :
    ∃ A : FrontierSubdivision S, range A.mark = f '' T := by
  let mark (i : Fin (M.length + 1)) := f (circlePoint (M.point i))
  let arc (i : Fin (M.length + 1)) : Path (mark i) (mark (finRotate (M.length + 1) i)) :=
    (gapPath M i).map hf
  have hArc (i : Fin (M.length + 1)) : arc i '' Ioo (0 : unitInterval) 1 = f '' gap M i := by
    change (fun t : unitInterval => f (gapPath M i t)) '' Ioo (0 : unitInterval) 1 = _
    rw [← image_image f (fun t : unitInterval => gapPath M i t), gapPath_open_image]
  have hm : range mark = f '' T := by
    change range (f ∘ fun i => circlePoint (M.point i)) = _
    rw [range_comp, M.covers]
  refine ⟨⟨M.length, hM, mark, hi.comp (period_point_injective M), arc,
    fun i => hi.comp (gapPath_injective M hM i), ?_, ?_, ?_⟩, hm⟩
  · apply le_antisymm
    · rintro z hz
      obtain ⟨i, t, rfl⟩ := mem_iUnion.mp hz
      rw [← hr]
      exact mem_range_self (gapPath M i t)
    · intro z hz
      rw [← hr] at hz
      obtain ⟨y, rfl⟩ := hz
      by_cases hy : y ∈ T
      · obtain ⟨i, hi'⟩ := (show y ∈ range (fun i => circlePoint (M.point i)) by
          rwa [M.covers])
        refine mem_iUnion.mpr ⟨i, 0, ?_⟩
        rw [Path.source]
        exact congrArg f hi'
      · obtain ⟨i, h⟩ := mem_iUnion.mp (show y ∈ ⋃ i, gap M i by rwa [iUnion_gap])
        obtain ⟨t, _, ht⟩ := (show f y ∈ arc i '' Ioo (0 : unitInterval) 1 by
          rw [hArc]; exact ⟨y, h, rfl⟩)
        exact mem_iUnion.mpr ⟨i, t, ht⟩
  · intro i
    rw [hArc, hm]
    apply Set.disjoint_left.mpr
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, he⟩
    have he' : z = y := hi he
    subst z
    have hy' : y ∈ ⋃ j, gap M j := mem_iUnion.mpr ⟨i, hy⟩
    rw [iUnion_gap] at hy'
    exact hy' hz
  · intro i j hij
    rw [hArc, hArc]
    apply Set.disjoint_left.mpr
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, he⟩
    have he' : z = y := hi he
    subst z
    exact Set.disjoint_left.mp (gaps_pairwise_disjoint M hij) hy hz

/-- Order any finite prescribed mark set on a convex chamber frontier.
Two auxiliary circle marks guarantee embedded arcs even for sparse input. -/
theorem exists_frontier_subdivision {S marks : Set ℂ} (hc : IsCompact S)
    (hv : Convex ℝ S) (hn : (interior S).Nonempty)
    (hmarks : marks ⊆ frontier S) (hfinite : marks.Finite) :
    ∃ A : FrontierSubdivision S, marks ⊆ range A.mark := by
  obtain ⟨f, hf, hi, hr⟩ := exists_frontier_circle hc hv hn
  let a := circlePoint 0
  let b := circlePoint (1 / 2)
  let T := insert a (insert b (f ⁻¹' marks))
  have ha : a ∈ T := mem_insert a _
  have hb : b ∈ T := mem_insert_of_mem a (mem_insert b _)
  have hab : a ≠ b := by
    intro h
    have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ))
      (a := (0 : ℝ)) (x := 0) (y := 1 / 2) (by constructor <;> norm_num)
      (by constructor <;> norm_num)).mp h
    norm_num at he
  have hT : T.Finite := ((hfinite.preimage hi.injOn).insert b).insert a
  obtain ⟨M⟩ := exists_periodMarks hT ⟨a, ha⟩
  obtain ⟨A, hA⟩ := exists_subdivision_from_circle f hf hi hr M (marks_length_pos M ha hb hab)
  refine ⟨A, ?_⟩
  intro z hz
  obtain ⟨y, rfl⟩ := (show z ∈ range f by rw [hr]; exact hmarks hz)
  rw [hA]
  exact ⟨y, mem_insert_of_mem a (mem_insert_of_mem b hz), rfl⟩

end Bolza.CutMeshPlanarNormalFrontierSubdivision
