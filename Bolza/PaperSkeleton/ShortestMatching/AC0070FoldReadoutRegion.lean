/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.KYGlobal.ShortestMatching
import Bolza.PaperSkeleton.ShortestMatching.AC0070FoldReadoutScalar

/-! Identify the scalar fold clauses with the ones in the existing compact region. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ShortestMatching.AC0070FoldReadoutRegion

open Theta
open KYGlobal.ShortestMatching (Admissible)
open AC0070FoldReadoutScalar (FoldClauses)
open scoped BigOperators

/-- This is a definitional readout of the existing region, including its separate
strict separation test. -/
theorem admissible_iff (p : Point) :
    Admissible p ↔
      Monotone p.lengths.val ∧ (∀ i, 2.73 < p.lengths.val i ∧ p.lengths.val i < 5.46) ∧
      0 ≤ p.ratios 0 ∧ (∀ i, -(1 / 2 : ℝ) ≤ p.ratios i ∧ p.ratios i ≤ 1 / 2) ∧
      (∀ i, Real.cosh ((7537 / 1000 : ℝ) / 4) ^ 2 *
        Real.sinh (p.lengths.val i / 2) ^ 2 <
        ((∑ k, Real.cosh (p.lengths.val k / 2) ^ 2) +
          2 * Real.cosh (p.lengths.val 0 / 2) * Real.cosh (p.lengths.val 1 / 2) *
            Real.cosh (p.lengths.val 2 / 2) - 1) *
        Real.cosh (p.lengths.val i / 2 * p.ratios i) ^ 2) ∧ FoldClauses p :=
  Iff.rfl

end Bolza.PaperSkeleton.ShortestMatching.AC0070FoldReadoutRegion
