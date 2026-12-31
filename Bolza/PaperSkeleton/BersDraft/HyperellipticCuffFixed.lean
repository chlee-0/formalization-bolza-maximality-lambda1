/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticSewing
public import Bolza.ThetaFamily.Dumbbell.PantsCuffTrace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticCuffFixed

open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.Quotient
open ThetaFamily.Dumbbell.PantsCuffTrace
open HyperellipticHexagon HyperellipticSewing

variable {l : Lengths} {t : Triple}

theorem sewnReflection_circle (S : ∀ b, HexagonReflection (hexagon l b))
    (i : Fin 3) (s : AddCircle (l.val i)) :
    sewnReflection S t (sewnCircle l t i s) = sewnCircle l t i (cuffMotion l t i s) := by
  change sewnReflection S t (proj l t (endPoint l t i false s)) = _
  rw [sewnReflection_proj, representative_endPoint]
  cases h : endFlip i false
  · rfl
  · exact (glue_eq l t i (cuffMotion l t i s)).symm

theorem separator_no_fixed (s : AddCircle (l.val 0)) : cuffMotion l t 0 s ≠ s := by
  intro h
  have hshift : ((l.val 0 / 2 : ℝ) : AddCircle (l.val 0)) = 0 := by
    have he : s + ((l.val 0 / 2 : ℝ) : AddCircle (l.val 0)) = s + 0 := by
      simpa only [cuffMotion, if_pos rfl, if_true, add_zero] using h
    exact add_left_cancel he
  have hn := AddCircle.norm_half_period_eq (l.val 0)
  have hp := l.property 0
  rw [hshift, norm_zero, abs_of_pos hp] at hn
  linarith

/-- The two fixed cuff parameters, in the seam-foot coordinate of the model. -/
def loopFixedParam (l : Lengths) (t : Triple) (i : Fin 3) : Bool → AddCircle (l.val i)
  | false => (((t i - l.val i / 2) / 2 : ℝ) : AddCircle (l.val i))
  | true => (((t i - l.val i / 2) / 2 + l.val i / 2 : ℝ) : AddCircle (l.val i))

theorem loopFixedParam_injective (i : Fin 3) : Function.Injective (loopFixedParam l t i) := by
  have h := ThetaFamily.Fold.fold_fixed_distinct (l.val i) (t i - l.val i / 2) (l.property i)
  intro a b hab
  cases a <;> cases b
  · rfl
  · exact (h hab).elim
  · exact (h hab.symm).elim
  · rfl

theorem loop_fixed_iff (i : Fin 3) (hi : i ≠ 0) (s : AddCircle (l.val i)) :
    cuffMotion l t i s = s ↔ ∃ b, s = loopFixedParam l t i b := by
  rw [cuffMotion, if_neg hi, ThetaFamily.Fold.fold_fixed_iff]
  constructor
  · rintro (h | h)
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  · rintro ⟨b, h⟩
    cases b
    · exact Or.inl h
    · exact Or.inr h

/-- Shifting the seam-foot coordinate by one quarter of the period gives
the equation `2s = t` in the centered coordinate. -/
theorem loop_fixed_iff_recentered (i : Fin 3) (hi : i ≠ 0) (s : AddCircle (l.val i)) :
    cuffMotion l t i s = s ↔
      let u := s + ((l.val i / 4 : ℝ) : AddCircle (l.val i))
      u + u = (t i : AddCircle (l.val i)) := by
  let a : AddCircle (l.val i) := ((l.val i / 4 : ℝ) : AddCircle (l.val i))
  let b : AddCircle (l.val i) := ((t i - l.val i / 2 : ℝ) : AddCircle (l.val i))
  have hab : b + (a + a) = (t i : AddCircle (l.val i)) := by
    change ((t i - l.val i / 2 : ℝ) : AddCircle (l.val i)) +
      (((l.val i / 4 : ℝ) : AddCircle (l.val i)) + ((l.val i / 4 : ℝ) : AddCircle (l.val i))) = _
    rw [← AddCircle.coe_add, ← AddCircle.coe_add]
    exact congrArg (fun r : ℝ => (r : AddCircle (l.val i))) (by ring)
  rw [cuffMotion, if_neg hi]
  change b - s = s ↔ (s + a) + (s + a) = (t i : AddCircle (l.val i))
  rw [sub_eq_iff_eq_add, ← hab, show (s + a) + (s + a) = (s + s) + (a + a) by abel,
    add_left_inj, eq_comm]

end Bolza.PaperSkeleton.BersDraft.HyperellipticCuffFixed
