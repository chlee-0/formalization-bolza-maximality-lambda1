/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Set.Finite.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistPeriodMarks

open Set

/-- One increasing list of the marks in a period starting at a mark. -/
structure PeriodMarks (S : Set UnitAddCircle) where
  length : ℕ
  start : ℝ
  point : Fin (length + 1) → ℝ
  strictMono_point : StrictMono point
  first : point 0 = start
  inPeriod : ∀ i, point i ∈ Ico start (start + 1)
  covers : range (fun i => (point i : UnitAddCircle)) = S

theorem exists_periodMarks {S : Set UnitAddCircle} (hS : S.Finite) (hne : S.Nonempty) :
    Nonempty (PeriodMarks S) := by
  classical
  obtain ⟨θ, hθ⟩ := hne
  obtain ⟨s, hs⟩ := (show Function.Surjective (fun t : ℝ => (t : UnitAddCircle)) from
    QuotientAddGroup.mk_surjective) θ
  let E := AddCircle.equivIco (1 : ℝ) s
  let lift : UnitAddCircle → ℝ := fun y => (E y).val
  have hco (y : UnitAddCircle) : (lift y : UnitAddCircle) = y := AddCircle.coe_equivIco
  have hstart : lift θ = s := by
    change (E θ).val = s
    rw [← hs]
    exact congrArg Subtype.val (AddCircle.equivIco_coe_eq (p := (1 : ℝ))
      (a := s) (x := s) ⟨le_rfl, lt_add_of_pos_right _ zero_lt_one⟩)
  let R := lift '' S
  have hR : R.Finite := hS.image lift
  let W := hR.toFinset
  have hsW : s ∈ W := hR.mem_toFinset.mpr ⟨θ, hθ, hstart⟩
  have hpos : 0 < W.card := Finset.card_pos.mpr ⟨s, hsW⟩
  let n := W.card - 1
  have hn : W.card = n + 1 := by dsimp [n]; omega
  let e := W.orderIsoOfFin hn
  let u (i : Fin (n + 1)) := (e i).val
  have huR (i : Fin (n + 1)) : u i ∈ R := hR.mem_toFinset.mp (e i).property
  have hper (i : Fin (n + 1)) : u i ∈ Ico s (s + 1) := by
    obtain ⟨y, _, hy⟩ := huR i
    exact hy ▸ (E y).property
  refine ⟨⟨n, s, u, fun i j hij => e.strictMono hij, ?_, hper, ?_⟩⟩
  · obtain ⟨i, h⟩ := e.surjective ⟨s, hsW⟩
    have heq : u i = s := congrArg Subtype.val h
    have hle : u 0 ≤ u i := e.monotone (Fin.zero_le i)
    rw [heq] at hle
    exact le_antisymm hle (hper 0).1
  · ext y
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨z, hz, he⟩ := huR i
      change (u i : UnitAddCircle) ∈ S
      rw [← he, hco]
      exact hz
    · intro hy
      have hWy : lift y ∈ W := hR.mem_toFinset.mpr (mem_image_of_mem lift hy)
      obtain ⟨i, hi⟩ := e.surjective ⟨lift y, hWy⟩
      exact ⟨i, (congrArg (fun t : W => (t.val : UnitAddCircle)) hi).trans (hco y)⟩

theorem PeriodMarks.point_mem {S : Set UnitAddCircle} (M : PeriodMarks S)
    (i : Fin (M.length + 1)) : (M.point i : UnitAddCircle) ∈ S := by
  have h : range (fun j => (M.point j : UnitAddCircle)) ⊆ S := by
    intro y hy
    rwa [M.covers] at hy
  exact h (mem_range_self i)

/-- Append the lift after one turn, so the last gap ends at the first mark. -/
def PeriodMarks.cuts {S : Set UnitAddCircle} (M : PeriodMarks S) : Fin (M.length + 2) → ℝ :=
  Fin.snoc M.point (M.start + 1)

theorem PeriodMarks.cuts_first {S : Set UnitAddCircle} (M : PeriodMarks S) : M.cuts 0 = M.start := by
  rw [PeriodMarks.cuts, Fin.snoc_apply_zero, M.first]

theorem PeriodMarks.cuts_last {S : Set UnitAddCircle} (M : PeriodMarks S) :
    M.cuts (Fin.last (M.length + 1)) = M.start + 1 :=
  Fin.snoc_last _ _

theorem PeriodMarks.cuts_strictMono {S : Set UnitAddCircle} (M : PeriodMarks S) : StrictMono M.cuts := by
  intro i j hij
  by_cases hj : j = Fin.last (M.length + 1)
  · subst j
    obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt hij)
    simpa only [PeriodMarks.cuts, Fin.snoc_castSucc, Fin.snoc_last] using (M.inPeriod k).2
  · obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last hj
    obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt (hij.trans (Fin.castSucc_lt_last j')))
    have h : i' < j' := hij
    simpa only [PeriodMarks.cuts, Fin.snoc_castSucc] using M.strictMono_point h

end Bolza.PaperSkeleton.BersDraft.CutMeshExistPeriodMarks
