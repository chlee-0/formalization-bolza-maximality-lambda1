/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ThetaCoordinates
import Mathlib.Analysis.SpecialFunctions.Arcosh

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.KYGlobal.ShortestMatching

open Model Theta ThetaCoordinates RationalBoxes
open scoped BigOperators

/-- The high spectral level used in the shortest-matching reduction. -/
def level : ℝ := 383818 / 100000

private def halfLength (p : Point) (i : Fin 3) : ℝ := p.lengths.val i / 2
private def c (p : Point) (i : Fin 3) : ℝ := Real.cosh (halfLength p i)
private def s (p : Point) (i : Fin 3) : ℝ := Real.sinh (halfLength p i)

private def disc (p : Point) : ℝ :=
  (∑ i, c p i ^ 2) + 2 * c p 0 * c p 1 * c p 2 - 1

private def sepTest (p : Point) (i : Fin 3) : Prop :=
  Real.cosh ((7537 / 1000 : ℝ) / 4) ^ 2 * s p i ^ 2 <
    disc p * Real.cosh (halfLength p i * p.ratios i) ^ 2

private def foldOffset (p : Point) (sign : Triple) (i : Fin 3) (far : Bool) : ℝ :=
  halfLength p i * (p.ratios i - if far then sign i else 0)

/-- The boundary distances in the hyperboloid formula of `dual-theta`.
For distinct labels the unused cosh is the sum minus the two used values. -/
private def foldDistance (p : Point) (sign : Triple) (i j : Fin 3) (e f : Bool) : ℝ :=
  let seamCosh := ((∑ k, c p k) - c p i - c p j + c p i * c p j) / (s p i * s p j)
  let q := foldOffset p sign i e
  let r := foldOffset p sign j f
  Real.arcosh (seamCosh * Real.cosh q * Real.cosh r + Real.sinh q * Real.sinh r)

/-- The ordered region left by theta-cap, theta-words and the two
alternative matching comparisons. The sign data also covers u_i = 0. -/
def Admissible (p : Point) : Prop :=
  Monotone p.lengths.val ∧ (∀ i, 2.73 < p.lengths.val i ∧ p.lengths.val i < 5.46) ∧
    0 ≤ p.ratios 0 ∧ (∀ i, -(1 / 2 : ℝ) ≤ p.ratios i ∧ p.ratios i ≤ 1 / 2) ∧
    (∀ i, sepTest p i) ∧
    ∃ sign : Triple,
      (∀ i, (sign i = 1 ∨ sign i = -1) ∧ p.ratios i = sign i * |p.ratios i|) ∧
      (∀ i j : Fin 3, i ≠ j → halfLength p i + halfLength p j ≤
        if sign i = sign j then
          foldDistance p sign i j false true + foldDistance p sign i j true false
        else foldDistance p sign i j false false + foldDistance p sign i j true true) ∧
      (∑ i, halfLength p i) ≤ ∑ i, foldDistance p sign i (i + 1) false false

/-- Geometric and spectral input from any-cut and the shortest matching. -/
def CompactReduction (T : ThetaFamily) : Prop :=
  ∀ Y : GenusTwo, level ≤ lambda1 Y.val →
    ∃ p : Point, Admissible p ∧ Isometric Y.val (atPoint T p).val

end Bolza.PaperSkeleton.KYGlobal.ShortestMatching
