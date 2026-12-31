/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionTestReadout
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionTestSplit
import Mathlib.Tactic.Linarith

/-! The literal S42 tests, with the normalizations of the KY
theta WP proposition and the finite comparison.

The estimates cover the cuff range, the twist and length bounds, and the
split into tests. The inputs include the fitted replay and the native systole bound.
-/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionRange

open KYFiniteReplay.Order22PhysicalComparison (tests)
open PaperSkeleton.Theta (Point)
open PaperSkeleton.KYGlobal.ShortestMatching (distortionTest)
open PaperSkeleton.WPLeaf (bolzaRatio)
open LengthMap (lengthEnergy lengthEnergy_long)
open scoped BigOperators
open AC0070ThetaDistortionTestReadout (test_lengthEnergy)
open AC0070ThetaDistortionTestSplit (distortionTest_eq)

theorem distortionTest_nonneg_of_long_cuff (p : Point) (h : ∃ i, 3.51 < p.lengths.val i) :
    0 ≤ distortionTest tests p := by
  rw [distortionTest_eq, test_lengthEnergy, lengthEnergy_long _ h]
  have hSquares : 0 ≤ ∑ i, (p.ratios i - bolzaRatio) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg (p.ratios i - bolzaRatio)
  linarith only [hSquares]

theorem cuff_le_of_distortionTest_neg (p : Point) (h : distortionTest tests p < 0) :
    ∀ i, p.lengths.val i ≤ 3.51 := by
  intro i
  by_contra hi
  exact (not_lt_of_ge (distortionTest_nonneg_of_long_cuff p ⟨i, lt_of_not_ge hi⟩)) h

/-- The negative test is exactly the strict scalar hypothesis of the KY theta WP proposition. -/
theorem strict_test (p : Point) (h : distortionTest tests p < 0) :
    tests.lengthEnergy p + 8 * (∑ i, (p.ratios i - bolzaRatio) ^ 2) < 1 / 12 := by
  rw [distortionTest_eq] at h
  exact sub_neg.mp h

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionRange
