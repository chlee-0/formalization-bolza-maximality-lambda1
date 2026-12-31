/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.ThetaCoordinates
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Basic

open Bolza.PaperSkeleton.RationalBoxes
open Bolza.PaperSkeleton.Theta (Point)
open Bolza.PaperSkeleton.ThetaCoordinates (coordinates)
open scoped BigOperators

structure Interval where
  lo : ℚ
  hi : ℚ

def Interval.contains (I : Interval) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

structure LengthCell where
  origin : ℚ
  width : ℚ
  index : Fin 3 → Nat

def LengthCell.lo (L : LengthCell) (i : Fin 3) : ℚ :=
  L.origin + L.width * (L.index i : ℚ)

def LengthCell.hi (L : LengthCell) (i : Fin 3) : ℚ :=
  L.lo i + L.width

def LengthCell.mid (L : LengthCell) (i : Fin 3) : ℚ :=
  L.lo i + L.width / 2

structure Cell where
  lengths : LengthCell
  twists : Fin 3 → Interval

def Cell.box (Q : Cell) : Box :=
  ⟨Sum.elim Q.lengths.lo (fun i => (Q.twists i).lo),
   Sum.elim Q.lengths.hi (fun i => (Q.twists i).hi)⟩

/-- Ordered indices select a closed representative on length faces. The
physical domain's ordering remains a separate condition on the point. -/
def Cell.active (Q : Cell) (x : Axis → ℝ) : Prop :=
  Monotone Q.lengths.index ∧ Q.box.contains x

abbrev Bits := Bool × Bool × Bool

def Bits.bit (b : Bits) : Fin 3 → Bool :=
  Fin.cases b.1 (Fin.cases b.2.1 (fun _ => b.2.2))

def Bits.ofFn (b : Fin 3 → Bool) : Bits := (b 0, b 1, b 2)

theorem Bits.ofFn_at (b : Fin 3 → Bool) (i : Fin 3) :
    (Bits.ofFn b).bit i = b i := by
  fin_cases i <;> rfl

/-- Low precedes high on each axis. This is the visit order in Appendix A. -/
def allBits : List Bits :=
  [(false,false,false), (false,false,true), (false,true,false), (false,true,true),
   (true,false,false), (true,false,true), (true,true,false), (true,true,true)]

theorem mem_allBits (b : Bits) : b ∈ allBits := by
  obtain ⟨a, c, d⟩ := b
  cases a <;> cases c <;> cases d <;> simp [allBits]

abbrev Trial := Fin 5 → ℤ

def trialNormSq (z : Trial) : ℝ := ∑ i, (z i : ℝ) ^ 2

/-- In the bridge to ShortestMatching, these are its Admissible predicate,
the two fields of TestFunctions, and the reference ratio in distortionTest. -/
structure Problem where
  admissible : Point → Prop
  ordered : ∀ p, admissible p → Monotone p.lengths.val
  lengthEnergy : Point → ℝ
  trialDeficit : Point → Trial → ℝ
  bolzaRatio : ℝ

def Problem.distortion (problem : Problem) (p : Point) : ℝ :=
  problem.lengthEnergy p + 8 * (∑ i, (p.ratios i - problem.bolzaRatio) ^ 2) - 1 / 12

/-- The boxwise part of the main finite-comparison interface. The trial column
is fixed outside the quantifier over the box. -/
def Decision (problem : Problem) (Q : Box) : Prop :=
  (∀ p, problem.admissible p → Q.contains (coordinates p) →
    problem.distortion p < -1 / 10000) ∨
  ∃ z : Trial, z ≠ 0 ∧ ∀ p, problem.admissible p → Q.contains (coordinates p) →
    problem.trialDeficit p z < -(1 / 10000 : ℝ) * trialNormSq z

end Bolza.KYFiniteReplay.Basic
