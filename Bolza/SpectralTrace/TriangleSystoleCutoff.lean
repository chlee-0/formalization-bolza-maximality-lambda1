/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.Gendulphe.Prop31.Hyperbolic
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Bolza.SpectralTrace.TriangleSystoleCutoff

open Bolza.Gendulphe.Prop31.Certificate (coshHi)
open Bolza.Gendulphe.Prop31.Hyperbolic (cosh_enclosure)

theorem cosh_three_fifths_lt : Real.cosh (3 / 5) < (1 + Real.sqrt 2) / 2 := by
  have hq : coshHi (3 / 5) ≤ (6 / 5 : ℚ) := by decide +kernel
  have hupper : Real.cosh (3 / 5) ≤ (6 / 5 : ℝ) := by
    have hc := (cosh_enclosure (3 / 5) (by norm_num) (by norm_num)).2
    have hq' := (Rat.cast_le (K := ℝ)).2 hq
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hc.trans hq'
  have hs : (7 / 5 : ℝ) < Real.sqrt 2 := by
    apply (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 7 / 5) (Real.sqrt_nonneg 2)).mp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  linarith only [hupper, hs]

/-- The strict support cutoff at `4d = 6/5` in the rotation sector gap. -/
theorem cutoff_lt_philippe_238 :
    (6 / 5 : ℝ) < 2 * Real.arcosh ((1 + Real.sqrt 2) / 2) := by
  have harg : 1 ≤ (1 + Real.sqrt 2) / 2 :=
    (Real.one_le_cosh (3 / 5)).trans cosh_three_fifths_lt.le
  have hhalf : (3 / 5 : ℝ) < Real.arcosh ((1 + Real.sqrt 2) / 2) := by
    apply (Real.cosh_strictMonoOn.lt_iff_lt
      (show 0 ≤ (3 / 5 : ℝ) by norm_num)
      (Real.arcosh_nonneg harg)).mp
    simpa only [Real.cosh_arcosh harg] using cosh_three_fifths_lt
  linarith only [hhalf]

end Bolza.SpectralTrace.TriangleSystoleCutoff
