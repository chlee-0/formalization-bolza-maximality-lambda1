/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.ReplayIntegerCheck

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22PrefixChunks

open Basic (Cell)
open Replay (Visit)
open PaperSkeleton.RationalBoxes (Box)

/-- Compute a candidate intermediate stack. Each part must verify its own
input and output stacks with the full integer checker. -/
def stackAfter : List Visit → List Cell → List Cell
  | [], pending => pending
  | _ :: _, [] => []
  | v :: tail, Q :: pending =>
    stackAfter tail (v.action.children (Replay.trimAll Q v.trims) ++ pending)

/-- Compose two exact runs at a common intermediate stack. -/
theorem append_run {data : Analytic.Tables} {xs ys : List Visit}
    {before middle after : List Cell} {front back : List Box}
    (h₁ : ReplayIntegerCheck.run data xs before = some (middle, front))
    (h₂ : ReplayIntegerCheck.run data ys middle = some (after, back)) :
    ReplayIntegerCheck.run data (xs ++ ys) before = some (after, front ++ back) := by
  unfold ReplayIntegerCheck.run at *
  induction xs generalizing before front with
  | nil =>
    change some (before, []) = some (middle, front) at h₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h₁)
    exact h₂
  | cons v vs ih =>
    cases before with
    | nil => simp [ReplayCheck.runWith] at h₁
    | cons Q pending =>
      by_cases hv : ReplayCheck.visitWith ReplayIntegerTrialCheck.check data Q v = true
      · simp only [ReplayCheck.runWith, hv, if_true] at h₁
        cases hr : ReplayCheck.runWith ReplayIntegerTrialCheck.check data vs
            (v.action.children (Replay.trimAll Q v.trims) ++ pending) with
        | none => simp [hr] at h₁
        | some result =>
          obtain ⟨remaining, leaves⟩ := result
          simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h₁
          obtain ⟨rfl, rfl⟩ := h₁
          have joined := ih hr
          simp only [List.cons_append, ReplayCheck.runWith, hv, if_true, joined,
            Option.map_some, List.append_assoc]
      · simp [ReplayCheck.runWith, hv] at h₁

end Bolza.KYFiniteReplay.Order22PrefixChunks

#print axioms Bolza.KYFiniteReplay.Order22PrefixChunks.append_run
