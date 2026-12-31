/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.QuarticBudgetMonotone

/-! Row 15 of the uniform quartic budget (measure level, one-sided).

Positivity of ψ, χ permits dropping only the nonpositive `−c_s ∫ m ψ χ` term, giving row 15.
The term is
`B_mass = 2Λ (|c_s − 2|/t²) (S²/2) (3 + t²M_u)/2` for `2Λ ∫ (c_s w − 2) ψ χ_f`, with
`w = 1 − m`, so `c_s w − 2 = (c_s − 2) − c_s m`, and `m, ψ, χ_f ≥ 0` (maximum principle),
`ψ ≤ k²/2 = S²t²/2`, `∫ χ_f ≤ (3 + t²M_u)/2`. Hence

    2λ ∫ (c_s (1 − m) − 2) ψ χ  ≤  2Λ (c_s − 2) (S²t²/2) (3 + t²M_u)/2  =  t⁴ B₀ = t⁴ q₁₅.

This is an UPPER bound only (the dropped term is nonpositive).

* `row15_source`: the bound with the literal row `Inputs.q I 14 = B₀`, for `c_s = csT t`.
  `2 ≤ c_s` comes from `QuarticBudgetMonotone.two_le_cs` with `0 < S t < 1`.
No integrability of the integrand is assumed: if it is not integrable its Bochner integral is 0.

Not here: the pointwise facts `m, ψ, χ ≥ 0`, `ψ ≤ S²t²/2`, the mass bound `∫ χ ≤ (3 + t²M_u)/2`,
the place of the term in the expansion, and all numerical values. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.FormRow15
open MeasureTheory

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Row 15: `2λ ∫ (c_s (1 − m) − 2) ψ χ ≤ t⁴ q₁₅` (upper bound). -/
theorem row15_source (I : QuarticBudgetMonotone.Inputs) (t lam : ℝ) (ht : 0 < t)
    (hS : 0 < I.S) (hk1 : I.S * t < 1)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ I.Lam) (hMu : 0 ≤ I.Mu)
    (m psi chi : X → ℝ)
    (hm : ∀ᵐ x ∂μ, 0 ≤ m x)
    (hpsi : ∀ᵐ x ∂μ, 0 ≤ psi x ∧ psi x ≤ I.S ^ 2 * t ^ 2 / 2)
    (hchi : ∀ᵐ x ∂μ, 0 ≤ chi x) (hchii : Integrable chi μ)
    (hmass : ∫ x, chi x ∂μ ≤ (3 + t ^ 2 * I.Mu) / 2) :
    2 * lam * ∫ x, (I.csT t * (1 - m x) - 2) * psi x * chi x ∂μ ≤
      t ^ 4 * QuarticBudgetMonotone.Inputs.q I 14 t := by
  set c := I.csT t with hcdef
  have hk : 0 < I.k t := mul_pos hS ht
  have hk1' : I.k t < 1 := hk1
  have hs0 : 0 < I.k t ^ 2 := by positivity
  have hs1 : I.k t ^ 2 < 1 := by nlinarith
  have hc2 : 2 ≤ c := QuarticBudgetMonotone.two_le_cs hs0 hs1
  have hc0 : 0 ≤ c := by linarith
  set P := I.S ^ 2 * t ^ 2 / 2 with hPdef
  have hP : 0 ≤ P := by positivity
  set B := (c - 2) * P * ((3 + t ^ 2 * I.Mu) / 2) with hBdef
  have hB : 0 ≤ B := by
    have : 0 ≤ 3 + t ^ 2 * I.Mu := by positivity
    have : 0 ≤ (3 + t ^ 2 * I.Mu) / 2 := by positivity
    exact mul_nonneg (mul_nonneg (by linarith) hP) this
  have hint : ∫ x, (c * (1 - m x) - 2) * psi x * chi x ∂μ ≤ B := by
    by_cases hf : Integrable (fun x => (c * (1 - m x) - 2) * psi x * chi x) μ
    · have hg : Integrable (fun x => (c - 2) * P * chi x) μ := hchii.const_mul _
      calc ∫ x, (c * (1 - m x) - 2) * psi x * chi x ∂μ
          ≤ ∫ x, (c - 2) * P * chi x ∂μ := by
            apply integral_mono_ae hf hg
            filter_upwards [hm, hpsi, hchi] with x hmx hpx hcx
            have h1 : c * (1 - m x) - 2 ≤ c - 2 := by nlinarith [mul_nonneg hc0 hmx]
            have hpc : 0 ≤ psi x * chi x := mul_nonneg hpx.1 hcx
            calc (c * (1 - m x) - 2) * psi x * chi x
                = (c * (1 - m x) - 2) * (psi x * chi x) := by ring
              _ ≤ (c - 2) * (psi x * chi x) := mul_le_mul_of_nonneg_right h1 hpc
              _ ≤ (c - 2) * (P * chi x) := by
                  apply mul_le_mul_of_nonneg_left _ (by linarith)
                  exact mul_le_mul_of_nonneg_right hpx.2 hcx
              _ = (c - 2) * P * chi x := by ring
        _ = (c - 2) * P * ∫ x, chi x ∂μ := integral_const_mul _ _
        _ ≤ B := mul_le_mul_of_nonneg_left hmass (mul_nonneg (by linarith) hP)
    · rw [integral_undef hf]
      exact hB
  have hq : QuarticBudgetMonotone.Inputs.q I 14 t = I.B0 t := rfl
  have hB0 : I.B0 t = I.Lam * I.S ^ 2 * (c - 2) * (3 + t ^ 2 * I.Mu) / (2 * t ^ 2) := rfl
  rw [hq, hB0]
  have htne : t ≠ 0 := ht.ne'
  calc 2 * lam * ∫ x, (c * (1 - m x) - 2) * psi x * chi x ∂μ
      ≤ 2 * lam * B := mul_le_mul_of_nonneg_left hint (by linarith)
    _ ≤ 2 * I.Lam * B := mul_le_mul_of_nonneg_right (by linarith) hB
    _ = t ^ 4 * (I.Lam * I.S ^ 2 * (c - 2) * (3 + t ^ 2 * I.Mu) / (2 * t ^ 2)) := by
        rw [hBdef, hPdef]
        field_simp

end Bolza.FormRow15

run_cmd do
  for n in [``Bolza.FormRow15.row15_source] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.FormRow15.row15_source
