/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.KYFiniteReplay.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.Sum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Analytic

open Bolza.KYFiniteReplay.Basic
open Bolza.PaperSkeleton.Theta (Lengths Point Triple)
open scoped BigOperators

/-- Lower triangle in each parity block. The sizes are 15 even and 6 odd. -/
abbrev Lower (n : Nat) := {ij : Fin n × Fin n // ij.2 ≤ ij.1}
abbrev MatrixEntry := Lower 5 ⊕ Lower 3
abbrev Basis := Fin 5 ⊕ Fin 3

/-- The ten monomials follow the export order 1, linear, then 00,01,02,11,12,22. -/
def monomial (x : Triple) (k : Fin 10) : ℝ :=
  match k.val with
  | 0 => 1
  | 1 => x 0
  | 2 => x 1
  | 3 => x 2
  | 4 => x 0 * x 0
  | 5 => x 0 * x 1
  | 6 => x 0 * x 2
  | 7 => x 1 * x 1
  | 8 => x 1 * x 2
  | _ => x 2 * x 2

def eval (a : Fin 10 → ℝ) (x : Triple) : ℝ := ∑ k, a k * monomial x k

/-- Coefficient intervals already include the order error in their constant
terms. There are 210 for P, 50 for H, 10 for q and one for U. -/
structure Block where
  center : Fin 3 → ℚ
  P : MatrixEntry → Fin 10 → Interval
  H : Fin 5 → Fin 10 → Interval
  q : Fin 10 → Interval
  U : Interval

def Block.xi (B : Block) (l : Lengths) : Triple :=
  fun i => (l.val i - (B.center i : ℝ)) / (65 / 1000)

def Block.contains (B : Block) (l : Lengths) : Prop := ∀ i, |B.xi l i| ≤ 1

structure Coefficients where
  P : MatrixEntry → Fin 10 → ℝ
  H : Fin 5 → Fin 10 → ℝ
  q : Fin 10 → ℝ

def Coefficients.enclosed (a : Coefficients) (B : Block) : Prop :=
  (∀ e k, (B.P e k).contains (a.P e k)) ∧
  (∀ i k, (B.H i k).contains (a.H i k)) ∧
  ∀ k, (B.q k).contains (a.q k)

def lowerEntry {n : Nat} (i j : Fin n) : Lower n :=
  ⟨(max i j, min i j), (min_le_left i j).trans (le_max_left i j)⟩

def Coefficients.matrix (a : Coefficients) (x : Triple) : Basis → Basis → ℝ
  | .inl i, .inl j => eval (a.P (.inl (lowerEntry i j))) x
  | .inr i, .inr j => eval (a.P (.inr (lowerEntry i j))) x
  | .inl _, .inr _ | .inr _, .inl _ => 0

/-- Unshifted basis column Dz. The odd components carry the factor four. -/
def trialColumn (u : Triple) (z : Trial) : Basis → ℝ
  | .inl i =>
    if i.val < 2 then (z i : ℝ)
    else Real.cos (Real.pi * u ⟨i.val - 2, by have hi := i.isLt; omega⟩) * (z i : ℝ)
  | .inr i =>
    4 * Real.sin (Real.pi * u i) * (z ⟨i.val + 2, by have hi := i.isLt; omega⟩ : ℝ)

def Coefficients.quadratic (a : Coefficients) (x : Triple) (y : Basis → ℝ) : ℝ :=
  ∑ i, ∑ j, y i * a.matrix x i j * y j

def Coefficients.mean (a : Coefficients) (x : Triple) (y : Basis → ℝ) : ℝ :=
  ∑ i, eval (a.H i) x * y (.inl i)

/-- One U for the entire block. Each length gets one set of coefficients
shared by both tests and by every twist and trial at that length. -/
def BlockEnclosure (problem : Problem) (B : Block) : Prop :=
  ∃ U : ℝ, B.U.contains U ∧ 0 ≤ U ∧ U < Real.pi ∧
  ∀ l : Lengths, B.contains l →
    ∃ a : Coefficients, a.enclosed B ∧ ∀ u : Triple,
      problem.lengthEnergy ⟨l, u⟩ ≤ eval a.q (B.xi l) ∧
      ∀ z : Trial,
        let y := trialColumn u z
        problem.trialDeficit ⟨l, u⟩ z ≤ a.quadratic (B.xi l) y +
          (383818 / 100000) / (2 * Real.pi - 2 * U) * (a.mean (B.xi l) y) ^ 2

structure Scalars where
  pi : Interval
  bolzaRatio : Interval
  cosh : ℚ → Option Interval
  sinh : ℚ → Option Interval
  phase : ℤ → Option (Interval × Interval)

def ScalarEnclosure (problem : Problem) (S : Scalars) : Prop :=
  S.pi.contains Real.pi ∧ S.bolzaRatio.contains problem.bolzaRatio ∧
  (∀ x I, S.cosh x = some I → I.contains (Real.cosh (x : ℝ))) ∧
  (∀ x I, S.sinh x = some I → I.contains (Real.sinh (x : ℝ))) ∧
  ∀ k C Sine, S.phase k = some (C, Sine) →
    C.contains (Real.cos (Real.pi * (k : ℝ) / 4096)) ∧
    Sine.contains (Real.sin (Real.pi * (k : ℝ) / 4096))

structure Tables where
  blocks : Array Block
  scalars : Scalars
  columns : Array Trial

/-- The two external analytic entries. Geometry and leaf rules consume these
entries with the same problem and table throughout a replay. -/
structure AnalyticInputs (problem : Problem) (data : Tables) : Prop where
  blockEnclosure : ∀ (i : Nat) (B : Block), data.blocks[i]? = some B → BlockEnclosure problem B
  scalarEnclosure : ScalarEnclosure problem data.scalars

end Bolza.KYFiniteReplay.Analytic
