/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Conditional row arithmetic for the forward 23 by 11 rule.
The inputs are the bounds on the nine full-surface raw integrals. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZRowArithmetic

private def massLower : ℝ := 2.7964569728
private def massUpper : ℝ := 2.7965570272
private def fieldLower : ℝ := 7.0065429835
private def fieldUpper : ℝ := 7.0066430165

private theorem mass_bounds {m : ℝ} (hm : |m ^ 2 - 2.796507| ≤ 0.0000500272) :
    massLower ≤ m ^ 2 ∧ m ^ 2 ≤ massUpper := by
  have h := abs_le.mp hm
  unfold massLower massUpper
  constructor <;> linarith only [h.1, h.2]

private theorem field_bounds {n : ℝ} (hn : |n ^ 2 - 7.006593| ≤ 0.0000500165) :
    fieldLower ≤ n ^ 2 ∧ n ^ 2 ≤ fieldUpper := by
  have h := abs_le.mp hn
  unfold fieldLower fieldUpper
  constructor <;> linarith only [h.1, h.2]

private theorem field_scale_bounds {n : ℝ} (hn : 0 < n)
    (hField : |n ^ 2 - 7.006593| ≤ 0.0000500165) : 2.646987 ≤ n ∧ n ≤ 2.647007 := by
  obtain ⟨hL, hU⟩ := field_bounds hField
  exact ⟨(sq_le_sq₀ (by norm_num) hn.le).mp
      ((by norm_num [fieldLower] : (2.646987 : ℝ) ^ 2 ≤ fieldLower).trans hL),
    (sq_le_sq₀ hn.le (by norm_num)).mp
      (hU.trans (by norm_num [fieldUpper] : fieldUpper ≤ (2.647007 : ℝ) ^ 2))⟩

/-- The raw intervals and the positive field scale suffice for the
wider signed splitting premise. -/
theorem alpha_interval {m n raw : ℝ} (hn : 0 < n)
    (hMass : |m ^ 2 - 2.796507| ≤ 0.0000500272)
    (hField : |n ^ 2 - 7.006593| ≤ 0.0000500165)
    (hRaw : |raw - (-14.810632 : ℝ)| ≤ 0.000302) :
    -2.0009 < raw / (m ^ 2 * n) ∧ raw / (m ^ 2 * n) < -2.0001 := by
  obtain ⟨hmL, hmU⟩ := mass_bounds hMass
  obtain ⟨hnL, hnU⟩ := field_scale_bounds hn hField
  have hd : 0 < m ^ 2 * n := mul_pos ((by norm_num [massLower] : 0 < massLower).trans_le hmL) hn
  have hL : massLower * 2.646987 ≤ m ^ 2 * n :=
    mul_le_mul hmL hnL (by norm_num) (sq_nonneg m)
  have hU : m ^ 2 * n ≤ massUpper * 2.647007 :=
    mul_le_mul hmU hnU hn.le (by norm_num [massUpper])
  have hr := abs_le.mp hRaw
  constructor
  · apply (lt_div_iff₀ hd).mpr
    calc
      (-2.0009 : ℝ) * (m ^ 2 * n) ≤ (-2.0009 : ℝ) * (massLower * 2.646987) :=
        mul_le_mul_of_nonpos_left hL (by norm_num)
      _ < -14.810934 := by norm_num [massLower]
      _ ≤ raw := by linarith only [hr.1]
  · apply (div_lt_iff₀ hd).mpr
    calc
      raw ≤ -14.810330 := by linarith only [hr.2]
      _ < (-2.0001 : ℝ) * (massUpper * 2.647007) := by norm_num [massUpper]
      _ ≤ (-2.0001 : ℝ) * (m ^ 2 * n) := mul_le_mul_of_nonpos_left hU (by norm_num)

theorem weighted_rows {m n rawEnergy rawMass : ℝ}
    (hMass : |m ^ 2 - 2.796507| ≤ 0.0000500272)
    (hField : |n ^ 2 - 7.006593| ≤ 0.0000500165)
    (hEnergy : |rawEnergy - 52.271212| ≤ 0.00162)
    (hWeighted : |rawMass - 14.241| ≤ 0.00005131) :
    2 * rawEnergy / (3 * n ^ 2 * m ^ 2) < 1.7789 ∧
      rawMass / (3 * n ^ 2 * m ^ 2) < 0.2424 := by
  have hL : 3 * fieldLower * massLower ≤ 3 * n ^ 2 * m ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left (field_bounds hField).1 (by norm_num))
      (mass_bounds hMass).1 (by norm_num [massLower]) (by positivity)
  have hd : 0 < 3 * n ^ 2 * m ^ 2 :=
    (by norm_num [massLower, fieldLower] : 0 < 3 * fieldLower * massLower).trans_le hL
  constructor
  · apply (div_lt_iff₀ hd).mpr
    calc
      2 * rawEnergy ≤ 2 * 52.272832 := by linarith only [(abs_le.mp hEnergy).2]
      _ < 1.7789 * (3 * fieldLower * massLower) := by norm_num [massLower, fieldLower]
      _ ≤ _ := mul_le_mul_of_nonneg_left hL (by norm_num)
  · apply (div_lt_iff₀ hd).mpr
    calc
      rawMass ≤ 14.24105131 := by linarith only [(abs_le.mp hWeighted).2]
      _ < 0.2424 * (3 * fieldLower * massLower) := by norm_num [massLower, fieldLower]
      _ ≤ _ := mul_le_mul_of_nonneg_left hL (by norm_num)

theorem square_rows {m rawMass rawEnergy : ℝ}
    (hMass : |m ^ 2 - 2.796507| ≤ 0.0000500272)
    (hRawMass : |rawMass - 2.630627| ≤ 0.00005106)
    (hRawEnergy : |rawEnergy - 21.725734| ≤ 0.00484) :
    0.3361 < rawMass / m ^ 4 ∧ rawMass / m ^ 4 < 0.3369 ∧
      rawEnergy / m ^ 4 < 2.7789 := by
  have hPow : m ^ 4 = (m ^ 2) ^ 2 := by ring
  obtain ⟨hmL, hmU⟩ := mass_bounds hMass
  have hL : massLower ^ 2 ≤ m ^ 4 := by
    rw [hPow]
    exact pow_le_pow_left₀ (by norm_num [massLower]) hmL 2
  have hU : m ^ 4 ≤ massUpper ^ 2 := by
    rw [hPow]
    exact pow_le_pow_left₀ (sq_nonneg m) hmU 2
  have hd : 0 < m ^ 4 := (by norm_num [massLower] : 0 < massLower ^ 2).trans_le hL
  refine ⟨(lt_div_iff₀ hd).mpr ?_, (div_lt_iff₀ hd).mpr ?_, (div_lt_iff₀ hd).mpr ?_⟩
  · calc
      0.3361 * m ^ 4 ≤ 0.3361 * massUpper ^ 2 := mul_le_mul_of_nonneg_left hU (by norm_num)
      _ < 2.63057594 := by norm_num [massUpper]
      _ ≤ rawMass := by linarith only [(abs_le.mp hRawMass).1]
  · calc
      rawMass ≤ 2.63067806 := by linarith only [(abs_le.mp hRawMass).2]
      _ < 0.3369 * massLower ^ 2 := by norm_num [massLower]
      _ ≤ _ := mul_le_mul_of_nonneg_left hL (by norm_num)
  · calc
      rawEnergy ≤ 21.730574 := by linarith only [(abs_le.mp hRawEnergy).2]
      _ < 2.7789 * massLower ^ 2 := by norm_num [massLower]
      _ ≤ _ := mul_le_mul_of_nonneg_left hL (by norm_num)

theorem mixed_row {m n raw : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hMass : |m ^ 2 - 2.796507| ≤ 0.0000500272)
    (hField : |n ^ 2 - 7.006593| ≤ 0.0000500165)
    (hRaw : |raw - 22.959155| ≤ 0.0017) :
    1.8541 < raw / (m ^ 3 * n) := by
  have hnU := (field_scale_bounds hn hField).2
  have hmU := (mass_bounds hMass).2
  have hmR : m ≤ 1.672292 := (sq_le_sq₀ hm.le (by norm_num)).mp
    (hmU.trans (by norm_num [massUpper] : massUpper ≤ (1.672292 : ℝ) ^ 2))
  have hU : m ^ 3 * n ≤ massUpper * 1.672292 * 2.647007 := by
    rw [show m ^ 3 = m ^ 2 * m by ring]
    exact mul_le_mul (mul_le_mul hmU hmR hm.le (by norm_num [massUpper])) hnU hn.le
      (by norm_num [massUpper])
  apply (lt_div_iff₀ (by positivity : 0 < m ^ 3 * n)).mpr
  calc
    1.8541 * (m ^ 3 * n) ≤ 1.8541 * (massUpper * 1.672292 * 2.647007) :=
      mul_le_mul_of_nonneg_left hU (by norm_num)
    _ < 22.957455 := by norm_num [massUpper]
    _ ≤ raw := by linarith only [(abs_le.mp hRaw).1]

theorem centered_mass_square {m raw : ℝ}
    (hMass : |m ^ 2 - 2.796507| ≤ 0.0000500272)
    (hRaw : |raw - 5.817369| ≤ 0.00005229) :
    raw / m ^ 4 - 9 / (4 * Real.pi) < (0.1669 : ℝ) ^ 2 := by
  have hL : massLower ^ 2 ≤ m ^ 4 := by
    rw [show m ^ 4 = (m ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (by norm_num [massLower]) (mass_bounds hMass).1 2
  have hd : 0 < m ^ 4 := (by norm_num [massLower] : 0 < massLower ^ 2).trans_le hL
  have hpi : Real.pi ≤ 3.141593 := by linarith only [Real.pi_lt_d20]
  have hconst : 9 / (4 * 3.141593 : ℝ) ≤ 9 / (4 * Real.pi) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hpi (by norm_num))
  have hfrac : raw / m ^ 4 < (0.1669 : ℝ) ^ 2 + 9 / (4 * 3.141593 : ℝ) := by
    apply (div_lt_iff₀ hd).mpr
    calc
      raw ≤ 5.81742129 := by linarith only [(abs_le.mp hRaw).2]
      _ < ((0.1669 : ℝ) ^ 2 + 9 / (4 * 3.141593)) * massLower ^ 2 := by norm_num [massLower]
      _ ≤ _ := mul_le_mul_of_nonneg_left hL (by norm_num)
  linarith only [hfrac, hconst]

end Bolza.KYBall.KYNativeZRowArithmetic

#print axioms Bolza.KYBall.KYNativeZRowArithmetic.alpha_interval
#print axioms Bolza.KYBall.KYNativeZRowArithmetic.weighted_rows
#print axioms Bolza.KYBall.KYNativeZRowArithmetic.square_rows
#print axioms Bolza.KYBall.KYNativeZRowArithmetic.mixed_row
#print axioms Bolza.KYBall.KYNativeZRowArithmetic.centered_mass_square
