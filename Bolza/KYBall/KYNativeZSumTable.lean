/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZMassSum

/-! The sample and subtotal interface of the table proof.
Sample endpoints use units of 2^-20. Subtotals and totals use units of 2^-64. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZSumTable

open scoped BigOperators
open KYNativeZMassExport (rootDen)
open KYNativeZMassSum (contribLo contribHi)

structure Table where
  samples : Fin 23 → Fin 11 → ℤ × ℤ
  subtotals : Fin 23 → ℤ × ℤ
  total : ℤ × ℤ

def Table.lo (T : Table) (i : Fin 23) (j : Fin 11) : ℚ := ((T.samples i j).1 : ℚ) / 2 ^ 20
def Table.hi (T : Table) (i : Fin 23) (j : Fin 11) : ℚ := ((T.samples i j).2 : ℚ) / 2 ^ 20

/-- The 23 subtotals enclose the weighted samples, and `total` is their sum. -/
structure Table.Checked (T : Table) : Prop where
  rows : ∀ i, ((T.subtotals i).1 : ℚ) / (rootDen : ℚ) ≤ (∑ j, contribLo i j (T.lo i j)) ∧
    (∑ j, contribHi i j (T.hi i j)) ≤ ((T.subtotals i).2 : ℚ) / (rootDen : ℚ)
  total : (∑ i, (T.subtotals i).1) = T.total.1 ∧ (∑ i, (T.subtotals i).2) = T.total.2

theorem Table.Checked.tolerance {T : Table} (h : T.Checked) {c r : ℚ}
    (hc : c - r ≤ (T.total.1 : ℚ) / (rootDen : ℚ) ∧ (T.total.2 : ℚ) / (rootDen : ℚ) ≤ c + r) {x : ℝ}
    (hx : x ∈ Set.Icc (((∑ i, ∑ j, contribLo i j (T.lo i j)) : ℚ) : ℝ)
      (((∑ i, ∑ j, contribHi i j (T.hi i j)) : ℚ) : ℝ)) : |x - (c : ℝ)| ≤ (r : ℝ) := by
  have hl : (T.total.1 : ℚ) / (rootDen : ℚ) ≤ ∑ i, ∑ j, contribLo i j (T.lo i j) := by
    rw [← h.total.1, Int.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => (h.rows i).1
  have hu : (∑ i, ∑ j, contribHi i j (T.hi i j)) ≤ (T.total.2 : ℚ) / (rootDen : ℚ) := by
    rw [← h.total.2, Int.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => (h.rows i).2
  have h₁ : ((c - r : ℚ) : ℝ) ≤ x := (Rat.cast_le.2 (hc.1.trans hl)).trans hx.1
  have h₂ : x ≤ ((c + r : ℚ) : ℝ) := hx.2.trans (Rat.cast_le.2 (hu.trans hc.2))
  push_cast at h₁ h₂
  exact abs_sub_le_iff.2 ⟨by linarith only [h₂], by linarith only [h₁]⟩

def Table.Fits (T : Table) (c r : ℚ) : Prop :=
  T.Checked ∧ c - r ≤ (T.total.1 : ℚ) / (rootDen : ℚ) ∧
    (T.total.2 : ℚ) / (rootDen : ℚ) ≤ c + r

theorem Table.Fits.tolerance {T : Table} {c r : ℚ} (h : T.Fits c r) {x : ℝ}
    (hx : x ∈ Set.Icc (((∑ i, ∑ j, contribLo i j (T.lo i j)) : ℚ) : ℝ)
      (((∑ i, ∑ j, contribHi i j (T.hi i j)) : ℚ) : ℝ)) : |x - (c : ℝ)| ≤ (r : ℝ) :=
  h.1.tolerance h.2 hx

end Bolza.KYBall.KYNativeZSumTable

#print axioms Bolza.KYBall.KYNativeZSumTable.Table.Fits.tolerance
