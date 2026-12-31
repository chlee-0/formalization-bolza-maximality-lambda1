/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The unnormalized Abel operator in Hejhal I, Proposition 4.1(i), (d). -/

noncomputable section

open MeasureTheory Set

namespace Bolza.SpectralTrace.AbelInversionBasic

/-- Hejhal's Abel operator in the nonnegative point-pair argument. -/
def abel (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ w in Ioi u, f w / Real.sqrt (w - u)

/-- Hejhal's inverse kernel formula on the nonnegative half-line. The derivative
within the half-line agrees with the ordinary derivative at every integration point
when the lower limit is nonnegative. -/
def phi (Q : ℝ → ℝ) (u : ℝ) : ℝ :=
  -abel (derivWithin Q (Ici 0)) u / Real.pi

theorem abel_const_mul (c : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    abel (fun w => c * f w) u = c * abel f u := by
  unfold abel
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
  simp only [div_eq_mul_inv, mul_assoc]

/-- The transform vanishes at and above any right support bound. -/
theorem abel_eq_zero_of_le {f : ℝ → ℝ} {M u : ℝ}
    (hf : ∀ w, M < w → f w = 0) (hu : M ≤ u) : abel f u = 0 := by
  unfold abel
  calc
    (∫ w in Ioi u, f w / Real.sqrt (w - u)) = ∫ _w in Ioi u, (0 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
      rw [hf w (hu.trans_lt (mem_Ioi.mp hw)), zero_div]
    _ = 0 := by simp

end Bolza.SpectralTrace.AbelInversionBasic
