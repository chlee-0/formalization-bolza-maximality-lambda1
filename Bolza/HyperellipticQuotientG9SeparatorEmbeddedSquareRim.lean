/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorSquareRim
import all Bolza.HyperellipticQuotientG9SeparatorSquareWord
import all Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSectorLoop
import Bolza.PaperSkeleton.MetricPants.ReferencePathJoin

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorEmbeddedSquareRim

open Set Function
open HyperellipticQuotientG9SeparatorTorusPieces HyperellipticQuotientG9SeparatorTorusArcs
open HyperellipticQuotientG9SeparatorSquareWord
open Bolza.PaperSkeleton.MetricPants.ReferencePathJoin (trans_injective)
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSectorLoop (simple_trans_loop)

private theorem lower_inj : Injective lower := fun _ _ h => congrArg Prod.fst h

private theorem right_inj : Injective right := fun _ _ h => congrArg Prod.snd h

private theorem upper_inj : Injective upper := by
  intro x y h
  exact unitInterval.symm_bijective.injective (congrArg Prod.fst h)

private theorem left_inj : Injective left := by
  intro x y h
  exact unitInterval.symm_bijective.injective (congrArg Prod.snd h)

private theorem lower_y {p : Square} (h : p ∈ range lower) : p.2 = 0 := by
  obtain ⟨t, rfl⟩ := h
  rfl

private theorem right_x {p : Square} (h : p ∈ range right) : p.1 = 1 := by
  obtain ⟨t, rfl⟩ := h
  rfl

private theorem upper_y {p : Square} (h : p ∈ range upper) : p.2 = 1 := by
  obtain ⟨t, rfl⟩ := h
  rfl

private theorem left_x {p : Square} (h : p ∈ range left) : p.1 = 0 := by
  obtain ⟨t, rfl⟩ := h
  rfl

private theorem lower_right_inj : Injective (lower.trans right) :=
  trans_injective lower right lower_inj right_inj
    (fun _ h₀ h₁ => Prod.ext (right_x h₁) (lower_y h₀))

private theorem first_three_inj : Injective ((lower.trans right).trans upper) := by
  apply trans_injective _ upper lower_right_inj upper_inj
  intro p hp h
  rw [Path.trans_range] at hp
  rcases hp with hp | hp
  · exact (zero_ne_one ((lower_y hp).symm.trans (upper_y h))).elim
  · exact Prod.ext (right_x hp) (upper_y h)

/-- The four-side parameter walk is injective up to its final return. -/
theorem walk_half_open : InjOn walk {t : unitInterval | (t : ℝ) < 1} := by
  unfold walk
  apply simple_trans_loop _ left first_three_inj left_inj
  intro p hp hl
  rw [Path.trans_range, Path.trans_range] at hp
  rcases hp with (h | h) | h
  · exact Or.inl (Prod.ext (left_x hl) (lower_y h))
  · exact (zero_ne_one ((left_x hl).symm.trans (right_x h))).elim
  · exact Or.inr (Prod.ext (left_x hl) (upper_y h))

/-- The square-torus frontier loop has a single traversal. -/
theorem rectangleLoop_half_open :
    InjOn (rectangleLoop 0) {t : unitInterval | (t : ℝ) < 1} := by
  intro s hs t ht he
  have h := congrArg (fun p : squareTorus => p.val) he
  rw [rectangleLoop_zero s, rectangleLoop_zero t] at h
  apply walk_half_open hs ht
  exact Prod.ext (far_injective (congrArg Prod.fst h)) (far_injective (congrArg Prod.snd h))

end Bolza.HyperellipticQuotientG9SeparatorEmbeddedSquareRim
