/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

public section

namespace Bolza.KYBall.FinalAlgebraOffdiag

/-- The KY cost depends only on the two quadratic values and their absolute bounds. -/
theorem cost {r δ β M g xSq ySq qx qy : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 9 / 100)
    (hβlo : -M / 2 ≤ β) (hβhi : β ≤ M / 4) (hM : M < 251 / 100)
    (hg : g = 2218 / 1000 - 117 / 100 * r)
    (hqx : |qx| ≤ δ * xSq) (hqy : |qy| ≤ δ * ySq)
    (hSq : xSq + ySq = r) :
    (β + g / 2) * qx + β * qy ≤ 174 / 100 * δ * r := by
  have hM0 : 0 ≤ M := by linarith only [hβlo, hβhi]
  have hg0 : 0 ≤ g := by linarith only [hg, hr']
  have hβ : |β| ≤ M / 2 := abs_le.mpr ⟨by linarith only [hβlo], by
    linarith only [hβhi, hM0]⟩
  have hShift : |β + g / 2| ≤ max (M / 2) (M / 4 + g / 2) := by
    apply abs_le.mpr
    constructor
    · have hMax := le_max_left (M / 2) (M / 4 + g / 2)
      linarith only [hMax, hβlo, hg0]
    · have hMax := le_max_right (M / 2) (M / 4 + g / 2)
      linarith only [hMax, hβhi]
  have hShift' : |β + g / 2| ≤ 174 / 100 :=
    hShift.trans (max_le (by linarith only [hM]) (by linarith only [hM, hg, hr]))
  have hβ' : |β| ≤ 174 / 100 := hβ.trans (by linarith only [hM])
  have hK : 0 ≤ (174 / 100 : ℝ) := by norm_num
  have hx : (β + g / 2) * qx ≤ 174 / 100 * (δ * xSq) := by
    calc
      _ ≤ |(β + g / 2) * qx| := le_abs_self _
      _ = |β + g / 2| * |qx| := abs_mul _ _
      _ ≤ _ := mul_le_mul hShift' hqx (abs_nonneg _) hK
  have hy : β * qy ≤ 174 / 100 * (δ * ySq) := by
    calc
      _ ≤ |β * qy| := le_abs_self _
      _ = |β| * |qy| := abs_mul _ _
      _ ≤ _ := mul_le_mul hβ' hqy (abs_nonneg _) hK
  calc
    _ ≤ 174 / 100 * (δ * xSq) + 174 / 100 * (δ * ySq) := add_le_add hx hy
    _ = 174 / 100 * (δ * (xSq + ySq)) := by rw [mul_add, mul_add]
    _ = _ := by rw [hSq, mul_assoc]

end Bolza.KYBall.FinalAlgebraOffdiag
