/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.KYFiniteReplay.Analytic
public import Bolza.KYFiniteReplay.LengthSplit
public import Bolza.KYFiniteReplay.TwistGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Replay interface: the coverage rules, the bounds and their normalized cutoffs.
Table dimensions follow the finite comparison inventory.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Replay

open Bolza.PaperSkeleton.RationalBoxes
open Bolza.PaperSkeleton.Theta (Point)
open Bolza.PaperSkeleton.ThetaCoordinates (coordinates)
open Bolza.KYFiniteReplay.Basic Bolza.KYFiniteReplay.Analytic
open TwistGeometry (Trim)
open scoped BigOperators

inductive GeometryTest where
  | separating (axis : Fin 3)
  | twoPath (axis partner : Fin 3)
  | threePath

inductive Action where
  | excludeOrder
  | excludeGeometry (test : GeometryTest)
  | splitLengths
  | splitTwists (cuts : Fin 3 → ℚ)
  | distortion (block : Nat) (upper : ℚ)
  | trial (block column : Nat) (normalizedUpper : ℚ)

/-- One source visit. The trims are sequential so a later upper trim can
use lower bounds established by earlier trims on the other axes. -/
structure Visit where
  trims : List Trim
  action : Action

def trimAll : Cell → List Trim → Cell
  | Q, [] => Q
  | Q, t :: ts => trimAll (t.apply Q) ts

def Action.children (Q : Cell) : Action → List Cell
  | .splitLengths => LengthSplit.children Q
  | .splitTwists cuts => TwistGeometry.children Q cuts
  | _ => []

def Action.leaves (Q : Cell) : Action → List Box
  | .distortion .. | .trial .. => [Q.box]
  | _ => []

/-- A monotonicity/refutation proof may consume scalar enclosures. It must
rule out every removed point on the current box. The new endpoint is kept. -/
def TrimChecked (problem : Problem) (data : Tables) (Q : Cell) (t : Trim) : Prop :=
  (Q.twists t.axis).lo ≤ t.endpoint ∧ t.endpoint ≤ (Q.twists t.axis).hi ∧
  (ScalarEnclosure problem data.scalars →
    ∀ p, problem.admissible p → Q.box.contains (coordinates p) →
      ¬ t.removes (coordinates p))

def TrimsChecked (problem : Problem) (data : Tables) : Cell → List Trim → Prop
  | _, [] => True
  | Q, t :: ts => TrimChecked problem data Q t ∧
      TrimsChecked problem data (t.apply Q) ts

theorem trimAll_active {problem : Problem} {data : Tables}
    (scalars : ScalarEnclosure problem data.scalars) (Q : Cell) (ts : List Trim)
    (checked : TrimsChecked problem data Q ts)
    (p : Point) (hp : problem.admissible p) (hx : Q.active (coordinates p)) :
    (trimAll Q ts).active (coordinates p) := by
  induction ts generalizing Q with
  | nil => exact hx
  | cons t ts ih =>
    exact ih _ checked.2 (t.preserves Q _ hx (checked.1.2.2 scalars p hp hx.2))

def InBlock (Q : Cell) (B : Block) : Prop :=
  ∀ i, B.center i - 65 / 1000 ≤ Q.lengths.lo i ∧ Q.lengths.hi i ≤ B.center i + 65 / 1000

theorem InBlock.contains {Q : Cell} {B : Block} (h : InBlock Q B)
    (p : Point) (hp : Q.box.contains (coordinates p)) : B.contains p.lengths := by
  intro i
  have hx : (Q.lengths.lo i : ℝ) ≤ p.lengths.val i ∧
      p.lengths.val i ≤ (Q.lengths.hi i : ℝ) := hp (.inl i)
  have hlo : ((B.center i - 65 / 1000 : ℚ) : ℝ) ≤ (Q.lengths.lo i : ℝ) :=
    Rat.cast_le.mpr (h i).1
  have hhi : (Q.lengths.hi i : ℝ) ≤ ((B.center i + 65 / 1000 : ℚ) : ℝ) :=
    Rat.cast_le.mpr (h i).2
  push_cast at hlo hhi
  change |(p.lengths.val i - (B.center i : ℝ)) / (65 / 1000)| ≤ (1 : ℝ)
  rw [abs_le]
  constructor
  · apply (le_div_iff₀ (by norm_num)).2
    linarith [hx.1]
  · apply (div_le_iff₀ (by norm_num)).2
    linarith [hx.2]

/-- Local instructions must justify their exact rational upper bounds.
The proofs of the source's interval expressions, polarization, and phase
bounds supply these local obligations. A saved rational sign alone does
not discharge them. A block lookup always uses the common input table. -/
def Action.checked (problem : Problem) (data : Tables) (Q : Cell) : Action → Prop
  | .excludeOrder => ¬ Monotone Q.lengths.index
  | .excludeGeometry _ =>
      ScalarEnclosure problem data.scalars →
        ∀ p, problem.admissible p → Q.box.contains (coordinates p) → False
  | .splitLengths => 0 < Q.lengths.width
  | .splitTwists cuts => ∀ i, (Q.twists i).lo ≤ cuts i ∧ cuts i ≤ (Q.twists i).hi
  | .distortion slot upper =>
      upper < -1 / 10000 ∧ ∃ B : Block, data.blocks[slot]? = some B ∧ InBlock Q B ∧
        (BlockEnclosure problem B → ScalarEnclosure problem data.scalars →
          ∀ p, problem.admissible p → Q.box.contains (coordinates p) →
            problem.distortion p ≤ (upper : ℝ))
  | .trial slot column upper =>
      upper < -1 / 10000 ∧ ∃ (B : Block) (z : Trial), data.blocks[slot]? = some B ∧ InBlock Q B ∧
        data.columns[column]? = some z ∧ z ≠ 0 ∧
        (BlockEnclosure problem B → ScalarEnclosure problem data.scalars →
          ∀ p, problem.admissible p → Q.box.contains (coordinates p) →
            problem.trialDeficit p z ≤ (upper : ℝ) * trialNormSq z)

private theorem normSq_pos (z : Trial) (hz : z ≠ 0) : 0 < trialNormSq z := by
  classical
  have hn : ∃ i, z i ≠ 0 := by
    by_contra! he
    exact hz (funext he)
  obtain ⟨i, hi⟩ := hn
  have hs : 0 < (z i : ℝ) ^ 2 := sq_pos_of_ne_zero (by exact_mod_cast hi)
  exact hs.trans_le (Finset.single_le_sum (f := fun j : Fin 5 => (z j : ℝ) ^ 2)
    (fun j _ => sq_nonneg (z j : ℝ)) (Finset.mem_univ i))

theorem Action.decisions {problem : Problem} {data : Tables}
    (inputs : AnalyticInputs problem data) (Q : Cell) (action : Action)
    (checked : action.checked problem data Q) :
    ∀ R ∈ action.leaves Q, Decision problem R := by
  cases action with
  | distortion slot upper =>
    obtain ⟨hneg, B, hB, _, hbound⟩ := checked
    intro R hR
    have he : R = Q.box := by simpa [Action.leaves] using hR
    subst R
    refine Or.inl fun p hp hx => (hbound (inputs.blockEnclosure slot B hB)
      inputs.scalarEnclosure p hp hx).trans_lt ?_
    exact_mod_cast hneg
  | trial slot column upper =>
    obtain ⟨hneg, B, z, hB, _, _, hz, hbound⟩ := checked
    intro R hR
    have he : R = Q.box := by simpa [Action.leaves] using hR
    subst R
    refine Or.inr ⟨z, hz, fun p hp hx =>
      (hbound (inputs.blockEnclosure slot B hB) inputs.scalarEnclosure p hp hx).trans_lt ?_⟩
    apply mul_lt_mul_of_pos_right _ (normSq_pos z hz)
    rw [← neg_div]
    exact_mod_cast hneg
  | excludeOrder | excludeGeometry | splitLengths | splitTwists =>
    simp [Action.leaves]

theorem Action.covers {problem : Problem} {data : Tables}
    (scalars : ScalarEnclosure problem data.scalars) (Q : Cell) (action : Action)
    (checked : action.checked problem data Q)
    (p : Point) (hp : problem.admissible p) (hx : Q.active (coordinates p)) :
    (∃ R ∈ action.children Q, R.active (coordinates p)) ∨
    (∃ R ∈ action.leaves Q, R.contains (coordinates p)) := by
  cases action with
  | excludeOrder => exact False.elim (checked hx.1)
  | excludeGeometry _ => exact False.elim (checked scalars p hp hx.2)
  | splitLengths =>
    exact Or.inl (LengthSplit.covers Q _ hx (problem.ordered p hp))
  | splitTwists cuts =>
    exact Or.inl (TwistGeometry.covers Q cuts _ hx)
  | distortion _ _ | trial _ _ _ =>
    exact Or.inr ⟨Q.box, by simp [Action.leaves], hx.2⟩

/-- A checked preorder consumes precisely the scheduled cells. The split's
children precede the pending siblings and trailing visits cannot be ignored. -/
inductive Checked (problem : Problem) (data : Tables) :
    List Cell → List Visit → List Box → Prop
  | done : Checked problem data [] [] []
  | visit {Q : Cell} {pending : List Cell} {v : Visit} {tail : List Visit} {leaves : List Box} :
      TrimsChecked problem data Q v.trims →
      v.action.checked problem data (trimAll Q v.trims) →
      Checked problem data (v.action.children (trimAll Q v.trims) ++ pending) tail leaves →
      Checked problem data (Q :: pending) (v :: tail) (v.action.leaves (trimAll Q v.trims) ++ leaves)

theorem covered {problem : Problem} {data : Tables}
    (scalars : ScalarEnclosure problem data.scalars) {roots : List Cell}
    {visits : List Visit} {leaves : List Box} (replay : Checked problem data roots visits leaves)
    (p : Point) (hp : problem.admissible p)
    (hroot : ∃ Q ∈ roots, Q.active (coordinates p)) :
    ∃ R ∈ leaves, R.contains (coordinates p) := by
  induction replay with
  | done =>
    obtain ⟨_, h, _⟩ := hroot
    simp at h
  | @visit Q pending v _ _ hTrim hAction _ ih =>
    obtain ⟨R, hR, hactive⟩ := hroot
    rcases List.mem_cons.mp hR with hHead | hPending
    · subst R
      have hAfter := trimAll_active scalars Q v.trims hTrim p hp hactive
      rcases v.action.covers scalars _ hAction p hp hAfter with hChild | hLeaf
      · obtain ⟨C, hC, hc⟩ := hChild
        obtain ⟨S, hS, hs⟩ := ih ⟨C, List.mem_append.mpr (Or.inl hC), hc⟩
        exact ⟨S, List.mem_append.mpr (Or.inr hS), hs⟩
      · obtain ⟨S, hS, hs⟩ := hLeaf
        exact ⟨S, List.mem_append.mpr (Or.inl hS), hs⟩
    · obtain ⟨S, hS, hs⟩ := ih ⟨R, List.mem_append.mpr (Or.inr hPending), hactive⟩
      exact ⟨S, List.mem_append.mpr (Or.inr hS), hs⟩

theorem decisions {problem : Problem} {data : Tables}
    (inputs : AnalyticInputs problem data) {roots : List Cell}
    {visits : List Visit} {leaves : List Box} (replay : Checked problem data roots visits leaves) :
    ∀ R ∈ leaves, Decision problem R := by
  induction replay with
  | done => simp
  | @visit Q _ v _ _ _ hAction _ ih =>
    intro R hR
    rcases List.mem_append.mp hR with hR | hR
    · exact v.action.decisions inputs _ hAction R hR
    · exact ih R hR

/-- The independent bridge to `ShortestMatching.FiniteComparison.boxes`.
Instantiate Problem with its Admissible, TestFunctions and reference ratio.
Block selection supplies rootCover. The separate FiniteComparison.rayleigh
field still requires the actual folded H¹ trial proof. -/
theorem finite_comparison_boxes_of_replay {problem : Problem} {data : Tables}
    (inputs : AnalyticInputs problem data) {roots : List Cell} {visits : List Visit}
    {leaves : List Box} (replay : Checked problem data roots visits leaves)
    (rootCover : ∀ p, problem.admissible p → ∃ Q ∈ roots, Q.active (coordinates p)) :
    ∃ cells : List Box,
      (∀ p, problem.admissible p → ∃ Q ∈ cells, Q.contains (coordinates p)) ∧
      ∀ Q ∈ cells, Decision problem Q :=
  ⟨leaves, fun p hp => covered inputs.scalarEnclosure replay p hp (rootCover p hp),
    decisions inputs replay⟩

end Bolza.KYFiniteReplay.Replay
