/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZNineSums
import Bolza.KYBall.KYNativeZEllipseInputs
import Bolza.KYBall.KYNativeZTotalQuadrature
import Bolza.KYBall.KYNativeZRuleBudget
import Bolza.KYBall.KYNativeZRowArithmetic
import Bolza.KYBall.KYNativeZSliceArithmetic

/-! From the 253 node checks and the slice inputs of the seven rows F2, alpha, SG, SF, U2, RU2, Q1
to their integrals on the square, and then to the row inequalities.
`RowInput` has the five inputs of one row: continuity, analyticity on the two ellipses, and the two frontier budgets.
`sums_of_nodes`: the seven sums from the node checks. `seven_integrals`: the tolerances that `KYNativeZRowArithmetic` reads.
`row_inequalities`: its conclusions for the seven integrals. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZNineClose

open Complex Set
open ThinPartFermi (Plane)
open ThinPartEllipseDomain (ellipse)
open ThinPartVertexGaussTensor (tensorIntegral)
open KYNativeZQuadrature (sliceError)
open KYNativeZEllipseInputs (slice_of_ellipse)
open KYNativeZTotalQuadrature (gauss_23_11_at_three)
open KYNativeZRuleBudget (raw_deviation_of rule_budgets wide_rule_budgets)
open KYNativeZSliceArithmetic (qBudget tBudget)
open KYNativeZNineSums (SevenTables Scale nodeCheck samples gaussSum seven_sums)
open KYNativeZDerivativeChart (sg ru2 q1 alpha)
open KYNativeZNineValueAnalytic (f2C sfC u2C)
open Bolza.Ac0060KyNineIntegrands (n2C)

/-- The real row on the square. -/
def realRow (F : ℂ → ℂ → ℂ) (p : Plane) : ℝ := (F p.1 p.2).re

/-- The integral of the real row on the unit square. -/
def integral (F : ℂ → ℂ → ℂ) : ℝ := tensorIntegral (realRow F) 0 1 0 1

/-- The inputs of the rule error for one row, with the budgets of index `k`. -/
structure RowInput (F : ℂ → ℂ → ℂ) (k : Fin 9) : Prop where
  continuous : ContinuousOn (realRow F) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  qAnalytic : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticOnNhd ℂ (fun q => F q (t : ℂ)) (ellipse 0 1 2)
  tAnalytic : ∀ q ∈ Icc (0 : ℝ) 1, AnalyticOnNhd ℂ (fun t => F (q : ℂ) t) (ellipse 0 1 3)
  qBound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ frontier (ellipse 0 1 2), ‖F q (t : ℂ)‖ ≤ (qBudget k : ℝ)
  tBound : ∀ q ∈ Icc (0 : ℝ) 1, ∀ t ∈ frontier (ellipse 0 1 3), ‖F (q : ℂ) t‖ ≤ (tBudget k : ℝ)

theorem budgets_nonneg : ∀ k, 0 ≤ qBudget k ∧ 0 ≤ tBudget k := by decide +kernel

/-- The error of the 23 by 11 rule for one row. -/
theorem RowInput.rule_error {F : ℂ → ℂ → ℂ} {k : Fin 9} (h : RowInput F k) :
    |integral F - gaussSum (realRow F)| ≤ sliceError 23 2 (qBudget k : ℝ) + sliceError 11 3 (tBudget k : ℝ) :=
  gauss_23_11_at_three (realRow F) h.continuous (by exact_mod_cast (budgets_nonneg k).1)
    (by exact_mod_cast (budgets_nonneg k).2)
    (fun t ht => slice_of_ellipse _ (fun q => F q (t : ℂ)) (by norm_num) (fun _ _ => rfl) (h.qAnalytic t ht) (h.qBound t ht))
    (fun q hq => slice_of_ellipse _ (fun t => F (q : ℂ) t) (by norm_num) (fun _ _ => rfl) (h.tAnalytic q hq) (h.tBound q hq))

/-- The inputs of the seven rows. -/
structure Inputs (c : ℝ) : Prop where
  F2 : RowInput (f2C c) 0
  alpha : RowInput (alpha c) 3
  SG : RowInput (sg c) 4
  SF : RowInput (fun q t => sfC (n2C c q t) c q t) 5
  U2 : RowInput (u2C c) 6
  RU2 : RowInput (ru2 c) 7
  Q1 : RowInput (q1 c) 8

/-- The conclusion of `seven_sums`. The theorems below read only this, thus any form of the tables can supply it. -/
def SevenSums (c : ℝ) : Prop :=
  |gaussSum (fun p => (f2C c p.1 p.2).re) - (5817369 / 1000000 : ℚ)| ≤ ((1 / 20000 : ℚ) : ℝ) ∧
  |gaussSum (fun p => (alpha c p.1 p.2).re) - (-1851329 / 125000 : ℚ)| ≤ ((1 / 5000 : ℚ) : ℝ) ∧
  |gaussSum (fun p => (sg c p.1 p.2).re) - (13067803 / 250000 : ℚ)| ≤ ((1 / 2000 : ℚ) : ℝ) ∧
  |gaussSum (fun p => (sfC (n2C c p.1 p.2) c p.1 p.2).re) - (14241 / 1000 : ℚ)| ≤ ((1 / 20000 : ℚ) : ℝ) ∧
  |gaussSum (fun p => (u2C c p.1 p.2).re) - (2630627 / 1000000 : ℚ)| ≤ ((1 / 20000 : ℚ) : ℝ) ∧
  |gaussSum (fun p => (ru2 c p.1 p.2).re) - (10862867 / 500000 : ℚ)| ≤ ((1 / 2000 : ℚ) : ℝ) ∧
  |gaussSum (fun p => (q1 c p.1 p.2).re) - (4591831 / 200000 : ℚ)| ≤ ((1 / 2000 : ℚ) : ℝ)

theorem sums_of_nodes {T : SevenTables} (hTables : T.Checked)
    {c : ℝ} (hc : Scale c) {m2 n2 : Fin 23 → Fin 11 → ℤ × ℤ}
    (hNodes : ∀ i j, nodeCheck i j (samples T m2 n2 i j) = true) : SevenSums c :=
  seven_sums hTables hc hNodes

private theorem RowInput.deviation {F : ℂ → ℂ → ℂ} {k : Fin 9} {centre tol bound : ℝ}
    (h : RowInput F k) (hSum : |gaussSum (realRow F) - centre| ≤ tol)
    (hBudget : sliceError 23 2 (qBudget k : ℝ) + sliceError 11 3 (tBudget k : ℝ) + tol ≤ bound) :
    |integral F - centre| ≤ bound :=
  raw_deviation_of h.rule_error hSum hBudget

set_option maxHeartbeats 1000000 in
/-- **The seven integrals with the tolerances of `KYNativeZRowArithmetic`.** -/
theorem seven_integrals {c : ℝ} (hSums : SevenSums c) (h : Inputs c) :
    |integral (f2C c) - 5.817369| ≤ 0.00005229 ∧
    |integral (alpha c) - (-14.810632)| ≤ 0.000302 ∧
    |integral (sg c) - 52.271212| ≤ 0.00162 ∧
    |integral (fun q t => sfC (n2C c q t) c q t) - 14.241| ≤ 0.00005131 ∧
    |integral (u2C c) - 2.630627| ≤ 0.00005106 ∧
    |integral (ru2 c) - 21.725734| ≤ 0.00484 ∧
    |integral (q1 c) - 22.959155| ≤ 0.0017 := by
  obtain ⟨s₀, s₃, s₄, s₅, s₆, s₇, s₈⟩ := hSums
  obtain ⟨b₀, -, -, -, -, b₅, b₆, -, -⟩ := rule_budgets
  obtain ⟨b₃, b₄, b₇, b₈⟩ := wide_rule_budgets
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hRow : |integral (f2C c) - ((5817369 / 1000000 : ℚ) : ℝ)| ≤ 0.00005229 :=
      h.F2.deviation s₀ (by convert b₀ using 2 <;> norm_num [qBudget, tBudget])
    simpa only [show ((5817369 / 1000000 : ℚ) : ℝ) = 5.817369 by norm_num] using hRow
  · have hRow : |integral (alpha c) - ((-1851329 / 125000 : ℚ) : ℝ)| ≤ 0.000302 :=
      h.alpha.deviation s₃ (by convert b₃ using 2 <;> norm_num [qBudget, tBudget])
    simpa only [show ((-1851329 / 125000 : ℚ) : ℝ) = (-14.810632) by norm_num] using hRow
  · have hRow : |integral (sg c) - ((13067803 / 250000 : ℚ) : ℝ)| ≤ 0.00162 :=
      h.SG.deviation s₄ (by convert b₄ using 2 <;> norm_num [qBudget, tBudget])
    simpa only [show ((13067803 / 250000 : ℚ) : ℝ) = 52.271212 by norm_num] using hRow
  · have hRow : |integral (fun q t => sfC (n2C c q t) c q t) - ((14241 / 1000 : ℚ) : ℝ)| ≤ 0.00005131 :=
      h.SF.deviation s₅ (by convert b₅ using 2 <;> norm_num [qBudget, tBudget])
    simpa only [show ((14241 / 1000 : ℚ) : ℝ) = 14.241 by norm_num] using hRow
  · have hRow : |integral (u2C c) - ((2630627 / 1000000 : ℚ) : ℝ)| ≤ 0.00005106 :=
      h.U2.deviation s₆ (by convert b₆ using 2 <;> norm_num [qBudget, tBudget])
    simpa only [show ((2630627 / 1000000 : ℚ) : ℝ) = 2.630627 by norm_num] using hRow
  · have hRow : |integral (ru2 c) - ((10862867 / 500000 : ℚ) : ℝ)| ≤ 0.00484 :=
      h.RU2.deviation s₇ (by convert b₇ using 2 <;> norm_num [qBudget, tBudget])
    simpa only [show ((10862867 / 500000 : ℚ) : ℝ) = 21.725734 by norm_num] using hRow
  · have hRow : |integral (q1 c) - ((4591831 / 200000 : ℚ) : ℝ)| ≤ 0.0017 :=
      h.Q1.deviation s₈ (by convert b₈ using 2 <;> norm_num [qBudget, tBudget])
    simpa only [show ((4591831 / 200000 : ℚ) : ℝ) = 22.959155 by norm_num] using hRow

/-- **The row inequalities.** `m ^ 2` and `n ^ 2` are the two raw integrals evaluated separately. -/
theorem row_inequalities {c m n : ℝ} (hSums : SevenSums c) (h : Inputs c) (hm : 0 < m) (hn : 0 < n)
    (hMass : |m ^ 2 - 2.796507| ≤ 0.0000500272) (hField : |n ^ 2 - 7.006593| ≤ 0.0000500165) :
    (-2.0009 < integral (alpha c) / (m ^ 2 * n) ∧ integral (alpha c) / (m ^ 2 * n) < -2.0001) ∧
    2 * integral (sg c) / (3 * n ^ 2 * m ^ 2) < 1.7789 ∧
    integral (fun q t => sfC (n2C c q t) c q t) / (3 * n ^ 2 * m ^ 2) < 0.2424 ∧
    integral (f2C c) / m ^ 4 - 9 / (4 * Real.pi) < (0.1669 : ℝ) ^ 2 ∧
    (0.3361 < integral (u2C c) / m ^ 4 ∧ integral (u2C c) / m ^ 4 < 0.3369) ∧
    integral (ru2 c) / m ^ 4 < 2.7789 ∧
    1.8541 < integral (q1 c) / (m ^ 3 * n) := by
  obtain ⟨r₀, r₃, r₄, r₅, r₆, r₇, r₈⟩ := seven_integrals hSums h
  obtain ⟨w₁, w₂⟩ := KYNativeZRowArithmetic.weighted_rows hMass hField r₄ r₅
  obtain ⟨u₁, u₂, u₃⟩ := KYNativeZRowArithmetic.square_rows hMass r₆ r₇
  exact ⟨KYNativeZRowArithmetic.alpha_interval hn hMass hField r₃, w₁, w₂,
    KYNativeZRowArithmetic.centered_mass_square hMass r₀, ⟨u₁, u₂⟩, u₃,
    KYNativeZRowArithmetic.mixed_row hm hn hMass hField r₈⟩

end Bolza.KYBall.KYNativeZNineClose

#print axioms Bolza.KYBall.KYNativeZNineClose.RowInput.rule_error
#print axioms Bolza.KYBall.KYNativeZNineClose.sums_of_nodes
#print axioms Bolza.KYBall.KYNativeZNineClose.seven_integrals
#print axioms Bolza.KYBall.KYNativeZNineClose.row_inequalities
