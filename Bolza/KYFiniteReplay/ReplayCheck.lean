/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.ReplayGeometryCheck
import Bolza.KYFiniteReplay.ReplayTrialCheck
import Bolza.KYFiniteReplay.ReplaySegment

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.ReplayCheck

open Basic (Cell Problem)
open Analytic (Tables)
open Replay (Action Visit trimAll)
open ReplaySegment (Segment)
open ReplayTrialCheck (orderCheck)
open PaperSkeleton.RationalBoxes (Box)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)
open scoped BigOperators

private def twistBudget (data : Tables) (Q : Cell) : ℚ :=
  ∑ i : Fin 3, DistortionReplay.twistUpper (Q.twists i) data.scalars.bolzaRatio

private def lengthBudget (data : Tables) (Q : Cell) (upper : ℚ) : ℚ :=
  upper + 1 / 12 - twistBudget data Q

private def distortion (data : Tables) (Q : Cell) (slot : Nat) (u : ℚ) : Bool :=
  match data.blocks[slot]? with
  | none => false
  | some B =>
    decide (u < -1 / 10000 ∧ Replay.InBlock Q B ∧ 0 < Q.lengths.width ∧ orderCheck Q) &&
      LengthReplayBounds.checkPairs B Q.lengths (lengthBudget data Q u)

private theorem distortion_sound {problem : Problem} {data : Tables} {Q : Cell}
    {slot : Nat} {u : ℚ} (h : distortion data Q slot u = true) :
    (Action.distortion slot u).checked problem data Q := by
  cases hB : data.blocks[slot]? with
  | none => simp [distortion, hB] at h
  | some B =>
    simp only [distortion, hB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hU, hBlock, hWidth, hOrder⟩, hPairs⟩ := h
    apply LengthReplayBounds.checked_distortion hU hB hBlock hWidth hOrder
      (LengthReplayBounds.pairBounds_of_check hPairs)
    change lengthBudget data Q u - 1 / 12 + twistBudget data Q ≤ u
    simp only [lengthBudget]
    linarith

abbrev TrialChecker := Tables → Cell → Nat → Nat → ℚ → Bool

def actionWith (trialCheck : TrialChecker) (data : Tables) (Q : Cell) : Action → Bool
  | .excludeOrder => decide (¬ orderCheck Q)
  | .excludeGeometry g => ReplayGeometryCheck.exclude data Q g
  | .splitLengths => decide (0 < Q.lengths.width)
  | .splitTwists cuts => decide (∀ i, (Q.twists i).lo ≤ cuts i ∧ cuts i ≤ (Q.twists i).hi)
  | .distortion slot u => distortion data Q slot u
  | .trial slot column u => trialCheck data Q slot column u

theorem actionWith_sound {trialCheck : TrialChecker} {problem : Problem} {data : Tables}
    {Q : Cell} {a : Action}
    (physical : ∀ p, problem.admissible p → Admissible p)
    (trialSound : ∀ {Q slot column u}, trialCheck data Q slot column u = true →
      (Action.trial slot column u).checked problem data Q)
    (h : actionWith trialCheck data Q a = true) : a.checked problem data Q := by
  cases a with
  | excludeOrder => exact (of_decide_eq_true h : ¬ orderCheck Q)
  | excludeGeometry g => exact ReplayGeometryCheck.exclude_sound physical h
  | splitLengths => exact (of_decide_eq_true h : 0 < Q.lengths.width)
  | splitTwists cuts =>
    exact (of_decide_eq_true h : ∀ i, (Q.twists i).lo ≤ cuts i ∧ cuts i ≤ (Q.twists i).hi)
  | distortion slot upper => exact distortion_sound h
  | trial slot column upper => exact trialSound h

def visitWith (trialCheck : TrialChecker) (data : Tables) (Q : Cell) (v : Visit) : Bool :=
  ReplayGeometryCheck.trims data Q v.trims && actionWith trialCheck data (trimAll Q v.trims) v.action

theorem visitWith_sound {trialCheck : TrialChecker} {problem : Problem} {data : Tables}
    {Q : Cell} {v : Visit}
    (physical : ∀ p, problem.admissible p → Admissible p)
    (trialSound : ∀ {Q slot column u}, trialCheck data Q slot column u = true →
      (Action.trial slot column u).checked problem data Q)
    (h : visitWith trialCheck data Q v = true) :
    Replay.TrimsChecked problem data Q v.trims ∧
      v.action.checked problem data (trimAll Q v.trims) := by
  have hh : ReplayGeometryCheck.trims data Q v.trims = true ∧
      actionWith trialCheck data (trimAll Q v.trims) v.action = true := by
    simpa only [visitWith, Bool.and_eq_true] using h
  exact ⟨ReplayGeometryCheck.trims_sound physical hh.1, actionWith_sound physical trialSound hh.2⟩

/-- Check a list of visits against the actual preorder stack. Success returns
the remaining stack and the leaves in visit order, so batches can be joined. -/
def runWith (trialCheck : TrialChecker) (data : Tables) :
    List Visit → List Cell → Option (List Cell × List Box)
  | [], pending => some (pending, [])
  | _ :: _, [] => none
  | v :: tail, Q :: pending =>
    if visitWith trialCheck data Q v then
      let R := trimAll Q v.trims
      (runWith trialCheck data tail (v.action.children R ++ pending)).map fun (after, leaves) =>
        (after, v.action.leaves R ++ leaves)
    else none

theorem runWith_sound {trialCheck : TrialChecker} {problem : Problem} {data : Tables} {vs : List Visit}
    {before after : List Cell} {leaves : List Box}
    (physical : ∀ p, problem.admissible p → Admissible p)
    (trialSound : ∀ {Q slot column u}, trialCheck data Q slot column u = true →
      (Action.trial slot column u).checked problem data Q)
    (h : runWith trialCheck data vs before = some (after, leaves)) : Segment problem data before after vs leaves := by
  induction vs generalizing before after leaves with
  | nil =>
    change some (before, []) = some (after, leaves) at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact fun hn => hn
  | cons v vs ih =>
    cases before with
    | nil => simp [runWith] at h
    | cons Q pending =>
      by_cases hv : visitWith trialCheck data Q v = true
      · let R := trimAll Q v.trims
        have hh := visitWith_sound physical trialSound hv
        have front : Segment problem data (Q :: pending) (v.action.children R ++ pending)
            [v] (v.action.leaves R) :=
          Segment.one (pending := pending) (v := v) hh.1 hh.2
        have hd : ((runWith trialCheck data vs (v.action.children R ++ pending)).map fun (a, ls) =>
            (a, v.action.leaves R ++ ls)) = some (after, leaves) := by
          simpa only [runWith, hv, if_true, R] using h
        cases hr : runWith trialCheck data vs (v.action.children R ++ pending) with
        | none =>
          simp [hr] at hd
        | some result =>
          obtain ⟨after', leaves'⟩ := result
          simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
          obtain ⟨rfl, rfl⟩ := hd
          exact Segment.append front (ih hr)
      · simp [runWith, hv] at h

abbrev action := actionWith ReplayTrialCheck.check
abbrev visit := visitWith ReplayTrialCheck.check
abbrev run := runWith ReplayTrialCheck.check

theorem action_sound {problem : Problem} {data : Tables} {Q : Cell} {a : Action}
    (physical : ∀ p, problem.admissible p → Admissible p)
    (h : action data Q a = true) : a.checked problem data Q :=
  actionWith_sound physical ReplayTrialCheck.sound h

theorem visit_sound {problem : Problem} {data : Tables} {Q : Cell} {v : Visit}
    (physical : ∀ p, problem.admissible p → Admissible p)
    (h : visit data Q v = true) :
    Replay.TrimsChecked problem data Q v.trims ∧
      v.action.checked problem data (trimAll Q v.trims) :=
  visitWith_sound physical ReplayTrialCheck.sound h

theorem run_sound {problem : Problem} {data : Tables} {vs : List Visit}
    {before after : List Cell} {leaves : List Box}
    (physical : ∀ p, problem.admissible p → Admissible p)
    (h : run data vs before = some (after, leaves)) : Segment problem data before after vs leaves :=
  runWith_sound physical ReplayTrialCheck.sound h

end Bolza.KYFiniteReplay.ReplayCheck

#print axioms Bolza.KYFiniteReplay.ReplayCheck.runWith_sound

#print axioms Bolza.KYFiniteReplay.ReplayCheck.visit_sound
#print axioms Bolza.KYFiniteReplay.ReplayCheck.run_sound
