/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.QuarticBudgetMonotone

/-! Row 9 of the uniform quartic budget: rescaling the raw trial terms (scalar level).

Rescaling the raw linear/quadratic trial
terms gives row 9, using raw energy `≤ (1+δ_m)R_φ`.
The raw trial `Φ₀` has mass `m_φ`, the
normalized trial is `Φ̂ = Φ₀/√m_φ`, so the φ-linear explicit terms carry `1/√m_φ` and the
φ-quadratic ones carry `1/m_φ`; `δ_m` bounds both `|1/m_φ − 1|` and `|1/√m_φ − 1|`. With the raw
linear part `L` and quadratic part `Q`,

    |(1/√m) L + (1/m) Q − (L + Q)| ≤ δ_m (|L| + |Q|) ≤ t⁴ δ_m (1+δ_m) C_Φ = t⁴ q₉,

`C_Φ = 4S³√(R_φ D_u) + 2S⁴R_φ + 6Λ(S²/2 + d_ψ)P₀`, from `|L| ≤ t⁴·4S³√E_raw√D_u`,
`|Q| ≤ t⁴(2S⁴E_raw + 6Λ(S²/2 + d_ψ)P₀)` and `E_raw ≤ (1+δ_m)R_φ`.

* `row9_source`: this bound with the literal row `Inputs.q I 8`.

Not here: the identification of `L`, `Q` with the raw explicit trial terms and their bounds, the
raw energy bound, the mass `m_φ`, and all numerical values. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.FormRow9
open QuarticBudgetMonotone

/-- Row 9: rescaling error of the raw linear and quadratic trial terms. -/
theorem row9_source (I : Inputs) (t m L Q Er : ℝ) (hm : 0 < m)
    (hS : 0 ≤ I.S) (hDu : 0 ≤ I.Du) (hLam : 0 ≤ I.Lam) (hd : 0 ≤ I.dpsi) (hP0 : 0 ≤ I.P0)
    (hR : 0 ≤ I.Rphi)
    (h1 : |1 / m - 1| ≤ I.dm) (h2 : |1 / Real.sqrt m - 1| ≤ I.dm)
    (hEr : 0 ≤ Er) (hEr1 : Er ≤ (1 + I.dm) * I.Rphi)
    (hL : |L| ≤ t ^ 4 * (4 * I.S ^ 3 * Real.sqrt Er * Real.sqrt I.Du))
    (hQ : |Q| ≤ t ^ 4 * (2 * I.S ^ 4 * Er + 6 * I.Lam * (I.S ^ 2 / 2 + I.dpsi) * I.P0)) :
    |(1 / Real.sqrt m) * L + (1 / m) * Q - (L + Q)| ≤ t ^ 4 * Inputs.q I 8 t := by
  have hδ : 0 ≤ I.dm := le_trans (abs_nonneg _) h1
  have ht4 : 0 ≤ t ^ 4 := by positivity
  have hone : 1 ≤ 1 + I.dm := by linarith
  -- √E_raw ≤ (1 + δ) √R_φ
  have hsqrt : Real.sqrt Er ≤ (1 + I.dm) * Real.sqrt I.Rphi := by
    calc Real.sqrt Er ≤ Real.sqrt ((1 + I.dm) * I.Rphi) := Real.sqrt_le_sqrt hEr1
      _ = Real.sqrt (1 + I.dm) * Real.sqrt I.Rphi := Real.sqrt_mul (by linarith) _
      _ ≤ (1 + I.dm) * Real.sqrt I.Rphi := by
          apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
          rw [Real.sqrt_le_left (by linarith)]
          nlinarith
  have hL' : |L| ≤ t ^ 4 * ((1 + I.dm) * (4 * I.S ^ 3 * Real.sqrt (I.Rphi * I.Du))) := by
    refine hL.trans (mul_le_mul_of_nonneg_left ?_ ht4)
    rw [Real.sqrt_mul hR]
    have hS3 : 0 ≤ 4 * I.S ^ 3 := by positivity
    calc 4 * I.S ^ 3 * Real.sqrt Er * Real.sqrt I.Du
        ≤ 4 * I.S ^ 3 * ((1 + I.dm) * Real.sqrt I.Rphi) * Real.sqrt I.Du := by
          apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_left hsqrt hS3
      _ = (1 + I.dm) * (4 * I.S ^ 3 * (Real.sqrt I.Rphi * Real.sqrt I.Du)) := by ring
  have hK : 0 ≤ 6 * I.Lam * (I.S ^ 2 / 2 + I.dpsi) * I.P0 := by positivity
  have hQ' : |Q| ≤ t ^ 4 * ((1 + I.dm) * (2 * I.S ^ 4 * I.Rphi +
      6 * I.Lam * (I.S ^ 2 / 2 + I.dpsi) * I.P0)) := by
    refine hQ.trans (mul_le_mul_of_nonneg_left ?_ ht4)
    have hS4 : 0 ≤ 2 * I.S ^ 4 := by positivity
    have e1 : 2 * I.S ^ 4 * Er ≤ 2 * I.S ^ 4 * ((1 + I.dm) * I.Rphi) :=
      mul_le_mul_of_nonneg_left hEr1 hS4
    have e2 : 6 * I.Lam * (I.S ^ 2 / 2 + I.dpsi) * I.P0 ≤
        (1 + I.dm) * (6 * I.Lam * (I.S ^ 2 / 2 + I.dpsi) * I.P0) := by nlinarith
    nlinarith
  have hsplit : (1 / Real.sqrt m) * L + (1 / m) * Q - (L + Q) =
      (1 / Real.sqrt m - 1) * L + (1 / m - 1) * Q := by ring
  have hq : Inputs.q I 8 t = I.dm * (1 + I.dm) * I.CPhi := rfl
  have hC : I.CPhi = 4 * I.S ^ 3 * Real.sqrt (I.Rphi * I.Du) + 2 * I.S ^ 4 * I.Rphi +
      6 * I.Lam * (I.S ^ 2 / 2 + I.dpsi) * I.P0 := rfl
  rw [hsplit, hq, hC]
  calc |(1 / Real.sqrt m - 1) * L + (1 / m - 1) * Q|
      ≤ |1 / Real.sqrt m - 1| * |L| + |1 / m - 1| * |Q| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ I.dm * |L| + I.dm * |Q| :=
        add_le_add (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
    _ ≤ I.dm * (t ^ 4 * ((1 + I.dm) * (4 * I.S ^ 3 * Real.sqrt (I.Rphi * I.Du)))) +
        I.dm * (t ^ 4 * ((1 + I.dm) * (2 * I.S ^ 4 * I.Rphi +
          6 * I.Lam * (I.S ^ 2 / 2 + I.dpsi) * I.P0))) :=
        add_le_add (mul_le_mul_of_nonneg_left hL' hδ) (mul_le_mul_of_nonneg_left hQ' hδ)
    _ = _ := by ring

end Bolza.FormRow9

run_cmd do
  for n in [``Bolza.FormRow9.row9_source] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.FormRow9.row9_source
