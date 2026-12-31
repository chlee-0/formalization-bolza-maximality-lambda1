/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.FormRow17
public import Bolza.QuarticEpsilonMonotone

/-! The two frame-weight terms of the trace numerator behind `ε₂'` and `ε₃'` (measure level).

In region II, the quadratic frame error in the mass uses the supremum bound `b + k⁴/2` for
`wh − ψ`. The linear frame-weight term in `J` is bounded by Cauchy–Schwarz. In that term use
`wh − ψ = w(h − ψ) − mψ` and `‖ψ‖₂ ≤ St²/2` to obtain `‖wh − ψ‖₂/t³ ≤ p/√(αβ) + S³t/2`.
With `g = wh − ψ`, frame error `aᵢ = φᵢ − φ̂ᵢ` (`∑ ‖aᵢ‖₂² ≤ η_p²`) and trial frame `φ̂`
(`φ̂ᵢ² ≤ P_φ`), these are the terms `−2λ∑ Mg(aᵢ)` and `−4λ∑ Mg(aᵢ, φ̂ᵢ)` of `TraceSplit.trace_split`
(`Mg = ∫ g ··`).

- `eps2_term`: `|2λ ∑ ∫ g aᵢ²| ≤ t² ε₂'(t)` (`Inputs.eps2`), from `|g| ≤ b + k⁴/2` a.e.
- `eps3_term`: `|2λ ∫ (2 ∑ aᵢ φ̂ᵢ) g| ≤ t³ · 4Λ η_p √(3P_φ) J` from `∫ g² ≤ (t³ J)²`
  (reuses `FormRow17.integral_cs` with `∑ φ̂ᵢ² ≤ 3P_φ`).
- `eps3_second`: the same with `J = p/√(αβ) + S³t/2`; the right side is `t³` times the second
  summand of `Inputs.eps3`.

Not here: the pointwise bound `|wh − ψ| ≤ b + k⁴/2` and the `L²` bound
`‖wh − ψ‖₂ ≤ t³(p/√(αβ) + S³t/2)` on the surface, the frame error `∑ ‖aᵢ‖₂² ≤ η_p²` (polar
alignment), `φ̂ᵢ² ≤ P_φ`, the other summands of `ε₃'`, and all numerical values. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.FormEpsTerms
open MeasureTheory

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- The quadratic frame error in the mass: `|2λ ∑ ∫ g aᵢ²| ≤ t² ε₂'(t)`. -/
theorem eps2_term (I : QuarticBudgetMonotone.Inputs) (t lam : ℝ) (ht : 0 < t) (hS : 0 < I.S)
    (hk1 : I.k t < 1) (hlam0 : 0 ≤ lam) (hlam : lam ≤ I.Lam)
    (a : Fin 3 → X → ℝ) (g : X → ℝ)
    (hg : ∀ᵐ x ∂μ, |g x| ≤ I.bLog t + I.k t ^ 4 / 2)
    (ha : ∀ i, Integrable (fun x => a i x ^ 2) μ)
    (hA : ∑ i, ∫ x, a i x ^ 2 ∂μ ≤ I.etap ^ 2) :
    |2 * lam * ∑ i, ∫ x, g x * a i x ^ 2 ∂μ| ≤ t ^ 2 * I.eps2 t := by
  set G := I.bLog t + I.k t ^ 4 / 2 with hGdef
  have hk0 : 0 < I.k t := mul_pos hS ht
  have hs0 : 0 < I.k t ^ 2 := by positivity
  have hs1 : I.k t ^ 2 < 1 := by nlinarith
  have hb : 0 < I.bLog t := by
    unfold QuarticBudgetMonotone.Inputs.bLog
    have := QuarticBudgetMonotone.logL_pos hs0 hs1
    linarith
  have hk4 : 0 ≤ I.k t ^ 4 / 2 := by positivity
  have hG : 0 ≤ G := by linarith
  have hi : ∀ i, |∫ x, g x * a i x ^ 2 ∂μ| ≤ G * ∫ x, a i x ^ 2 ∂μ := by
    intro i
    calc |∫ x, g x * a i x ^ 2 ∂μ| = ‖∫ x, g x * a i x ^ 2 ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖g x * a i x ^ 2‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, G * a i x ^ 2 ∂μ := by
          apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _)
            ((ha i).const_mul G)
          filter_upwards [hg] with x hx
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (a i x))]
          exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
      _ = G * ∫ x, a i x ^ 2 ∂μ := integral_const_mul _ _
  have hsum : |∑ i, ∫ x, g x * a i x ^ 2 ∂μ| ≤ G * I.etap ^ 2 :=
    calc |∑ i, ∫ x, g x * a i x ^ 2 ∂μ| ≤ ∑ i, |∫ x, g x * a i x ^ 2 ∂μ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, G * ∫ x, a i x ^ 2 ∂μ := Finset.sum_le_sum fun i _ => hi i
      _ = G * ∑ i, ∫ x, a i x ^ 2 ∂μ := by rw [Finset.mul_sum]
      _ ≤ G * I.etap ^ 2 := mul_le_mul_of_nonneg_left hA hG
  have he : t ^ 2 * I.eps2 t = 2 * I.Lam * (G * I.etap ^ 2) := by
    unfold QuarticBudgetMonotone.Inputs.eps2
    rw [← hGdef]
    have ht2 : t ^ 2 ≠ 0 := by positivity
    field_simp <;> ring
  rw [he, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * lam)]
  have hB : 0 ≤ G * I.etap ^ 2 := mul_nonneg hG (sq_nonneg _)
  calc 2 * lam * |∑ i, ∫ x, g x * a i x ^ 2 ∂μ| ≤ 2 * lam * (G * I.etap ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by linarith)
    _ ≤ 2 * I.Lam * (G * I.etap ^ 2) := mul_le_mul_of_nonneg_right (by linarith) hB

/-- The linear frame-weight term of `J`: `|2λ ∫ (2 ∑ aᵢ φ̂ᵢ) g| ≤ t³ · 4Λ η_p √(3P_φ) J`. -/
theorem eps3_term (I : QuarticBudgetMonotone.Inputs) (t lam J : ℝ) (ht : 0 < t)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ I.Lam) (hP : 0 ≤ I.Pphi) (hη : 0 ≤ I.etap) (hJ : 0 ≤ J)
    (a ph : Fin 3 → X → ℝ) (g : X → ℝ) (hph : ∀ i, ∀ᵐ x ∂μ, ph i x ^ 2 ≤ I.Pphi)
    (ha : ∀ i, Integrable (fun x => a i x ^ 2) μ) (hg : Integrable (fun x => g x ^ 2) μ)
    (hA : ∑ i, ∫ x, a i x ^ 2 ∂μ ≤ I.etap ^ 2) (hB : ∫ x, g x ^ 2 ∂μ ≤ (t ^ 3 * J) ^ 2) :
    |2 * lam * ∫ x, (2 * ∑ i, a i x * ph i x) * g x ∂μ| ≤
      t ^ 3 * (4 * I.Lam * I.etap * Real.sqrt (3 * I.Pphi) * J) := by
  have hG : 0 ≤ t ^ 3 * J := mul_nonneg (by positivity) hJ
  have hall : ∀ᵐ x ∂μ, ∀ i, ph i x ^ 2 ≤ I.Pphi := ae_all_iff.mpr hph
  have hu : ∀ᵐ x ∂μ, ∑ i, ph i x ^ 2 ≤ 3 * I.Pphi := by
    filter_upwards [hall] with x hx
    calc ∑ i, ph i x ^ 2 ≤ ∑ _i : Fin 3, I.Pphi := Finset.sum_le_sum fun i _ => hx i
      _ = 3 * I.Pphi := by simp
  have hcs := FormRow17.integral_cs μ a ph g (3 * I.Pphi) I.etap (t ^ 3 * J)
    (by linarith) hη hG hu ha hg hA hB
  have e1 : ∫ x, (2 * ∑ i, a i x * ph i x) * g x ∂μ =
      2 * ∫ x, (∑ i, a i x * ph i x) * g x ∂μ := by
    rw [← integral_const_mul]; congr 1; ext x; ring
  rw [e1, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * lam), abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hB0 : 0 ≤ Real.sqrt (3 * I.Pphi) * I.etap * (t ^ 3 * J) := by
    have := Real.sqrt_nonneg (3 * I.Pphi)
    positivity
  calc 2 * lam * (2 * |∫ x, (∑ i, a i x * ph i x) * g x ∂μ|)
      ≤ 2 * lam * (2 * (Real.sqrt (3 * I.Pphi) * I.etap * (t ^ 3 * J))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (by norm_num)) (by linarith)
    _ ≤ 2 * I.Lam * (2 * (Real.sqrt (3 * I.Pphi) * I.etap * (t ^ 3 * J))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = t ^ 3 * (4 * I.Lam * I.etap * Real.sqrt (3 * I.Pphi) * J) := by ring

/-- `eps3_term` with the source `J = p/√(αβ) + S³t/2`: `t³` times the second summand of `ε₃'`. -/
theorem eps3_second (I : QuarticBudgetMonotone.Inputs) (t lam : ℝ) (ht : 0 < t)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ I.Lam) (hP : 0 ≤ I.Pphi) (hη : 0 ≤ I.etap)
    (hJ : 0 ≤ I.p t / Real.sqrt (I.alpha t * I.beta t) + I.S ^ 3 * t / 2)
    (a ph : Fin 3 → X → ℝ) (g : X → ℝ) (hph : ∀ i, ∀ᵐ x ∂μ, ph i x ^ 2 ≤ I.Pphi)
    (ha : ∀ i, Integrable (fun x => a i x ^ 2) μ) (hg : Integrable (fun x => g x ^ 2) μ)
    (hA : ∑ i, ∫ x, a i x ^ 2 ∂μ ≤ I.etap ^ 2)
    (hB : ∫ x, g x ^ 2 ∂μ ≤
      (t ^ 3 * (I.p t / Real.sqrt (I.alpha t * I.beta t) + I.S ^ 3 * t / 2)) ^ 2) :
    |2 * lam * ∫ x, (2 * ∑ i, a i x * ph i x) * g x ∂μ| ≤
      t ^ 3 * (4 * I.Lam * I.etap * Real.sqrt (3 * I.Pphi) *
        (I.p t / Real.sqrt (I.alpha t * I.beta t) + I.S ^ 3 * t / 2)) :=
  eps3_term μ I t lam _ ht hlam0 hlam hP hη hJ a ph g hph ha hg hA hB

end Bolza.FormEpsTerms

run_cmd do
  for n in [``Bolza.FormEpsTerms.eps2_term, ``Bolza.FormEpsTerms.eps3_term,
      ``Bolza.FormEpsTerms.eps3_second] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.FormEpsTerms.eps2_term
#print axioms Bolza.FormEpsTerms.eps3_term
#print axioms Bolza.FormEpsTerms.eps3_second
