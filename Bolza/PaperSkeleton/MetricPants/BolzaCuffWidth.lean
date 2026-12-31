/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.Systolic
import Bolza.PaperSkeleton.BersDraft.BoxTraceAreaDisplacement
import Bolza.SpectralTrace.OverlapStep
import Bolza.SystoleTrace

/-! The width test for each cuff on the reference surface. -/

set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.BolzaCuffWidth

open Model ClosedGeodesics
open scoped ENNReal

/-- The half-width `9/16` satisfies the single-cuff systolic test for any
reference axis with translation length at most the Bolza cuff length. -/
theorem width_test (B : Reference.BolzaWitness) {g : (Reference.surface B).group}
    (hLength : translationLength (Reference.surface B) g ≤ WPLeaf.bolzaLength) :
    2 * (9 / 16 : ℝ) + translationLength (Reference.surface B) g / 2 <
      (systole (Reference.surface B)).toReal := by
  have hs : WPLeaf.bolzaLength ≤ (systole (Reference.surface B)).toReal := by
    have h := ENNReal.toReal_mono
      (BersDraft.BoxTraceAreaDisplacement.systole_finite_positive (Reference.surface B)).1
      (BolzaFN.reference_lower B)
    have ha : 0 ≤ 2 * BolzaFN.a := mul_nonneg (by norm_num) BolzaFN.a_pos.le
    rw [ENNReal.toReal_ofReal ha] at h
    simpa only [BolzaFN.length_eq] using h
  have hThree : 3 < WPLeaf.bolzaLength :=
    SpectralTrace.OverlapStep.three_lt_systole BolzaFN.length_pos.le SystoleTrace.cosh_systole
  linarith only [hs, hThree, hLength]

end Bolza.PaperSkeleton.MetricPants.BolzaCuffWidth

#print axioms Bolza.PaperSkeleton.MetricPants.BolzaCuffWidth.width_test
