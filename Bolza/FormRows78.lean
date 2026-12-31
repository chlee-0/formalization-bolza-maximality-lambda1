/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.QuarticBudgetMonotone

/-! Rows 7 and 8 of the uniform quartic budget (measure level).

The bound `|ψ − ψ̃| ≤ d_ψ t²` from the residual barrier lemma gives rows 7–8. The explicit
quartic terms `P_4` contain `λ_B ∫(m uᵢ² − 2uᵢ²ψ̃ + 2mφᵢ²ψ̃)` with the barrier ψ̃ in place of the
true `ψ = L₀⁻¹m`. Replacing ψ by ψ̃ costs, with `e = ψ − ψ̃`,

    |2λ ∑ᵢ ∫ uᵢ² e|      ≤ 2Λ d_ψ t² · M_u t²   = t⁴ q₇,
    |2λ ∑ᵢ ∫ m φᵢ² e|    ≤ 2Λ · 3P_φ · t² · d_ψ t² = t⁴ q₈,

using `∑ ∫ uᵢ² ≤ M_u t²`, `φᵢ² ≤ P_φ`, `m ≥ 0`, `∫ m = t²`, `0 ≤ λ ≤ Λ`.

* `row7_source`, `row8_source`: these two bounds with the literal rows `Inputs.q I 6`,
  `Inputs.q I 7`. No integrability of the products is assumed: the bounds use
  `integral_mono_of_nonneg` against the integrable majorant.

Not here: the pointwise bound `|ψ − ψ̃| ≤ d_ψ t²` (maximum principle in the residual
barrier lemma), the identification of these terms in the energy expansion, and all numerical values. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.FormRows78
open MeasureTheory

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Row 7: the barrier error in `−2λ ∑ ∫ uᵢ² ψ̃`. -/
theorem row7_source (I : QuarticBudgetMonotone.Inputs) (t lam : ℝ) (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ I.Lam) (hd : 0 ≤ I.dpsi) (hMu : 0 ≤ I.Mu)
    (u : Fin 3 → X → ℝ) (e : X → ℝ) (he : ∀ᵐ x ∂μ, |e x| ≤ I.dpsi * t ^ 2)
    (hint : ∀ i, Integrable (fun x => u i x ^ 2) μ)
    (hmass : ∑ i, ∫ x, u i x ^ 2 ∂μ ≤ I.Mu * t ^ 2) :
    |2 * lam * ∑ i, ∫ x, u i x ^ 2 * e x ∂μ| ≤ t ^ 4 * QuarticBudgetMonotone.Inputs.q I 6 t := by
  have hdt : 0 ≤ I.dpsi * t ^ 2 := mul_nonneg hd (sq_nonneg t)
  have hi : ∀ i, |∫ x, u i x ^ 2 * e x ∂μ| ≤ I.dpsi * t ^ 2 * ∫ x, u i x ^ 2 ∂μ := by
    intro i
    calc |∫ x, u i x ^ 2 * e x ∂μ| = ‖∫ x, u i x ^ 2 * e x ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖u i x ^ 2 * e x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, u i x ^ 2 * (I.dpsi * t ^ 2) ∂μ := by
          apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _)
            ((hint i).mul_const _)
          filter_upwards [he] with x hx
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
      _ = I.dpsi * t ^ 2 * ∫ x, u i x ^ 2 ∂μ := by rw [integral_mul_const]; ring
  have hsum : |∑ i, ∫ x, u i x ^ 2 * e x ∂μ| ≤ I.dpsi * t ^ 2 * (I.Mu * t ^ 2) :=
    calc |∑ i, ∫ x, u i x ^ 2 * e x ∂μ| ≤ ∑ i, |∫ x, u i x ^ 2 * e x ∂μ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, I.dpsi * t ^ 2 * ∫ x, u i x ^ 2 ∂μ := Finset.sum_le_sum fun i _ => hi i
      _ = I.dpsi * t ^ 2 * ∑ i, ∫ x, u i x ^ 2 ∂μ := by rw [Finset.mul_sum]
      _ ≤ I.dpsi * t ^ 2 * (I.Mu * t ^ 2) := mul_le_mul_of_nonneg_left hmass hdt
  have hq : QuarticBudgetMonotone.Inputs.q I 6 t = 2 * I.Lam * I.dpsi * I.Mu := rfl
  rw [hq, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * lam)]
  have hB : 0 ≤ I.dpsi * t ^ 2 * (I.Mu * t ^ 2) := mul_nonneg hdt (mul_nonneg hMu (sq_nonneg t))
  calc 2 * lam * |∑ i, ∫ x, u i x ^ 2 * e x ∂μ|
      ≤ 2 * lam * (I.dpsi * t ^ 2 * (I.Mu * t ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (by linarith)
    _ ≤ 2 * I.Lam * (I.dpsi * t ^ 2 * (I.Mu * t ^ 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) hB
    _ = t ^ 4 * (2 * I.Lam * I.dpsi * I.Mu) := by ring

/-- Row 8: the barrier error in `2λ ∑ ∫ m φᵢ² ψ̃`. -/
theorem row8_source (I : QuarticBudgetMonotone.Inputs) (t lam : ℝ) (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ I.Lam) (hd : 0 ≤ I.dpsi) (hP : 0 ≤ I.Pphi)
    (phi : Fin 3 → X → ℝ) (m e : X → ℝ) (he : ∀ᵐ x ∂μ, |e x| ≤ I.dpsi * t ^ 2)
    (hm0 : ∀ᵐ x ∂μ, 0 ≤ m x) (hmi : Integrable m μ) (hmint : ∫ x, m x ∂μ = t ^ 2)
    (hphi : ∀ i, ∀ᵐ x ∂μ, phi i x ^ 2 ≤ I.Pphi) :
    |2 * lam * ∑ i, ∫ x, m x * phi i x ^ 2 * e x ∂μ| ≤
      t ^ 4 * QuarticBudgetMonotone.Inputs.q I 7 t := by
  have hdt : 0 ≤ I.dpsi * t ^ 2 := mul_nonneg hd (sq_nonneg t)
  have hi : ∀ i, |∫ x, m x * phi i x ^ 2 * e x ∂μ| ≤ I.Pphi * I.dpsi * t ^ 4 := by
    intro i
    calc |∫ x, m x * phi i x ^ 2 * e x ∂μ| = ‖∫ x, m x * phi i x ^ 2 * e x ∂μ‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖m x * phi i x ^ 2 * e x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, m x * (I.Pphi * (I.dpsi * t ^ 2)) ∂μ := by
          apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _)
            (hmi.mul_const _)
          filter_upwards [he, hm0, hphi i] with x hx hmx hpx
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hmx, abs_of_nonneg (sq_nonneg _)]
          calc m x * phi i x ^ 2 * |e x| ≤ (m x * I.Pphi) * (I.dpsi * t ^ 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hpx hmx) hx (abs_nonneg _)
                  (mul_nonneg hmx hP)
            _ = m x * (I.Pphi * (I.dpsi * t ^ 2)) := by ring
      _ = I.Pphi * I.dpsi * t ^ 4 := by rw [integral_mul_const, hmint]; ring
  have hsum : |∑ i, ∫ x, m x * phi i x ^ 2 * e x ∂μ| ≤ 3 * (I.Pphi * I.dpsi * t ^ 4) :=
    calc |∑ i, ∫ x, m x * phi i x ^ 2 * e x ∂μ| ≤ ∑ i, |∫ x, m x * phi i x ^ 2 * e x ∂μ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 3, I.Pphi * I.dpsi * t ^ 4 := Finset.sum_le_sum fun i _ => hi i
      _ = 3 * (I.Pphi * I.dpsi * t ^ 4) := by rw [Fin.sum_univ_three]; ring
  have hq : QuarticBudgetMonotone.Inputs.q I 7 t = 6 * I.Lam * I.dpsi * I.Pphi := rfl
  rw [hq, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * lam)]
  have hB : 0 ≤ 3 * (I.Pphi * I.dpsi * t ^ 4) := by
    have : 0 ≤ t ^ 4 := by positivity
    exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hP hd) this)
  calc 2 * lam * |∑ i, ∫ x, m x * phi i x ^ 2 * e x ∂μ|
      ≤ 2 * lam * (3 * (I.Pphi * I.dpsi * t ^ 4)) := mul_le_mul_of_nonneg_left hsum (by linarith)
    _ ≤ 2 * I.Lam * (3 * (I.Pphi * I.dpsi * t ^ 4)) :=
        mul_le_mul_of_nonneg_right (by linarith) hB
    _ = t ^ 4 * (6 * I.Lam * I.dpsi * I.Pphi) := by ring

end Bolza.FormRows78

run_cmd do
  for n in [``Bolza.FormRows78.row7_source, ``Bolza.FormRows78.row8_source] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.FormRows78.row7_source
#print axioms Bolza.FormRows78.row8_source
