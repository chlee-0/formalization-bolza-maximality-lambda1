/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Theta
public import Bolza.PaperSkeleton.RationalBoxes
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ThetaCoordinates
open Theta RationalBoxes

def coordinates (p : Point) : Axis → ℝ :=
  Sum.elim p.lengths.val p.ratios

theorem mirror_contains {Q : Box} {p : Point} (h : Q.mirror.contains (coordinates p)) :
    Q.contains (coordinates p.mirror) := by
  intro a
  cases a with
  | inl i => exact h (.inl i)
  | inr i =>
    have hi := h (.inr i)
    change ((-Q.hi (.inr i) : ℚ) : ℝ) ≤ p.ratios i ∧
      p.ratios i ≤ ((-Q.lo (.inr i) : ℚ) : ℝ) at hi
    push_cast at hi
    change (Q.lo (.inr i) : ℝ) ≤ -p.ratios i ∧ -p.ratios i ≤ (Q.hi (.inr i) : ℝ)
    exact ⟨by linarith [hi.2], by linarith [hi.1]⟩

end Bolza.PaperSkeleton.ThetaCoordinates
