/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.KYGlobal.ShortestMatching
import Bolza.WPNativeBolzaEvaluation

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.KYGlobal.ShortestMatching

open Model Theta ThetaCoordinates RationalBoxes
open scoped BigOperators

/-- Analytic interpretations of the finite tests. The first function is
the length-map energy and the second is the centered deficit of f_z at
the level Lambda sharp. Their connection to the actual maps and H1
trial functions is part of the finite and chart obligations. -/
structure TestFunctions where
  lengthEnergy : Point → ℝ
  trialDeficit : Point → (Fin 5 → ℤ) → ℝ

def distortionTest (tests : TestFunctions) (p : Point) : ℝ :=
  let uB := Real.arcosh ((5 + 4 * Real.sqrt 2) / 7) / WPNativeBolzaEvaluation.systole
  tests.lengthEnergy p + 8 * (∑ i, (p.ratios i - uB) ^ 2) - 1 / 12

/-- A finite rational cover with one test per box and the Rayleigh
interpretation of the single five-dimensional trial. -/
structure FiniteComparison (T : ThetaFamily) (tests : TestFunctions) : Prop where
  boxes : ∃ cells : List Box,
    (∀ p, Admissible p → ∃ Q ∈ cells, Q.contains (coordinates p)) ∧
    ∀ Q ∈ cells,
      (∀ p, Admissible p → Q.contains (coordinates p) → distortionTest tests p < -1 / 10000) ∨
      ∃ z : Fin 5 → ℤ, z ≠ 0 ∧ ∀ p, Admissible p → Q.contains (coordinates p) →
        tests.trialDeficit p z < -(1 / 10000 : ℝ) * ∑ i, ((z i : ℤ) : ℝ) ^ 2
  rayleigh : ∀ p, Admissible p → level ≤ lambda1 (atPoint T p).val →
    ∀ z, 0 ≤ tests.trialDeficit p z

end Bolza.PaperSkeleton.KYGlobal.ShortestMatching
