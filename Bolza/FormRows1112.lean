/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.QuarticBudgetMonotone
public import Bolza.FormRow17

/-! Rows 11 and 12 of the uniform quartic budget (measure level).

The energy expansion and Cauchy–Schwarz give rows 2–6 and 10–12. The two terms are:

    row 11  `mass_mphiupsi = 2 Λ S⁴ √3 t √M_u`:  `4 Λ ∫ m (∑ φᵢ uᵢ) ψ`  (order t⁵),
    row 12  `mass_muupsi   = Λ S⁴ t² M_u`:       `2 Λ ∫ m (∑ uᵢ²) ψ`    (order t⁶),

with `0 ≤ m = |μ|² ≤ k² = S²t²` and `0 ≤ ψ ≤ k²/2` pointwise, `∑ ‖φᵢ‖₂² ≤ 3` and
`∑ ‖uᵢ‖₂² ≤ M_u t²`. So, with `K = S⁴t⁴/2`,

    |4λ ∫ m (∑ φᵢuᵢ) ψ| ≤ 4Λ K √3 √(M_u) t = t⁴ q₁₁,
    |2λ ∑ᵢ ∫ m uᵢ² ψ|   ≤ 2Λ K M_u t²     = t⁴ q₁₂.

* `amgm_abs`: `|a b| ≤ (c a² + b²/c)/2` for `c > 0`.
* `row11_source`: the first bound, by the termwise AM–GM inequality for every `c > 0` and
  `FormRow17.opt_le` (Cauchy–Schwarz in optimized form). Literal row `Inputs.q I 10`.
* `row12_source`: the second bound. Literal row `Inputs.q I 11`.
No integrability of the products is assumed: both bounds use `integral_mono_of_nonneg` against an
integrable majorant built from `φᵢ²`, `uᵢ²`.

Not here: the pointwise bounds `m ≤ S²t²`, `0 ≤ ψ ≤ S²t²/2` (maximum principle), the place of
these terms in the energy expansion, and all numerical values. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.FormRows1112
open MeasureTheory

/-- Termwise AM–GM: `|a b| ≤ (c a² + b²/c)/2` for every `c > 0`. -/
theorem amgm_abs (a b c : ℝ) (hc : 0 < c) : |a * b| ≤ (c * a ^ 2 + b ^ 2 / c) / 2 := by
  rw [abs_mul, ← sq_abs a, ← sq_abs b]
  set p := |a|
  set q := |b|
  have key : (c * p ^ 2 + q ^ 2 / c) / 2 - p * q = (c * p - q) ^ 2 / (2 * c) := by
    field_simp
    ring
  have h0 : 0 ≤ (c * p - q) ^ 2 / (2 * c) := by positivity
  linarith

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Row 11: `|4λ ∫ m (∑ φᵢ uᵢ) ψ| ≤ t⁴ q₁₁`. -/
theorem row11_source (I : QuarticBudgetMonotone.Inputs) (t lam : ℝ) (ht : 0 ≤ t)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ I.Lam) (hMu : 0 ≤ I.Mu)
    (phi u : Fin 3 → X → ℝ) (m psi : X → ℝ)
    (hm : ∀ᵐ x ∂μ, 0 ≤ m x ∧ m x ≤ I.S ^ 2 * t ^ 2)
    (hpsi : ∀ᵐ x ∂μ, 0 ≤ psi x ∧ psi x ≤ I.S ^ 2 * t ^ 2 / 2)
    (hphi : ∀ i, Integrable (fun x => phi i x ^ 2) μ)
    (hu : ∀ i, Integrable (fun x => u i x ^ 2) μ)
    (hA : ∑ i, ∫ x, phi i x ^ 2 ∂μ ≤ 3)
    (hB : ∑ i, ∫ x, u i x ^ 2 ∂μ ≤ I.Mu * t ^ 2) :
    |4 * lam * ∫ x, m x * (∑ i, phi i x * u i x) * psi x ∂μ| ≤
      t ^ 4 * QuarticBudgetMonotone.Inputs.q I 10 t := by
  set K := I.S ^ 4 * t ^ 4 / 2 with hKdef
  have hK : 0 ≤ K := by positivity
  have hsA : Integrable (fun x => ∑ i, phi i x ^ 2) μ := integrable_finsetSum _ fun i _ => hphi i
  have hsB : Integrable (fun x => ∑ i, u i x ^ 2) μ := integrable_finsetSum _ fun i _ => hu i
  have hiA : ∫ x, ∑ i, phi i x ^ 2 ∂μ = ∑ i, ∫ x, phi i x ^ 2 ∂μ :=
    integral_finsetSum _ fun i _ => hphi i
  have hiB : ∫ x, ∑ i, u i x ^ 2 ∂μ = ∑ i, ∫ x, u i x ^ 2 ∂μ :=
    integral_finsetSum _ fun i _ => hu i
  have key : ∀ c : ℝ, 0 < c → |∫ x, m x * (∑ i, phi i x * u i x) * psi x ∂μ| ≤
      (c * (3 * K) + K * I.Mu * t ^ 2 / c) / 2 := by
    intro c hc
    have hmaj : Integrable
        (fun x => K * ((c * ∑ i, phi i x ^ 2 + (∑ i, u i x ^ 2) / c) / 2)) μ :=
      (((hsA.const_mul c).add (hsB.div_const c)).div_const 2).const_mul K
    calc |∫ x, m x * (∑ i, phi i x * u i x) * psi x ∂μ|
        = ‖∫ x, m x * (∑ i, phi i x * u i x) * psi x ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖m x * (∑ i, phi i x * u i x) * psi x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, K * ((c * ∑ i, phi i x ^ 2 + (∑ i, u i x ^ 2) / c) / 2) ∂μ := by
          apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _) hmaj
          filter_upwards [hm, hpsi] with x hmx hpx
          have hF : |∑ i, phi i x * u i x| ≤
              (c * ∑ i, phi i x ^ 2 + (∑ i, u i x ^ 2) / c) / 2 := by
            calc |∑ i, phi i x * u i x| ≤ ∑ i, |phi i x * u i x| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ i, (c * phi i x ^ 2 + u i x ^ 2 / c) / 2 :=
                  Finset.sum_le_sum fun i _ => amgm_abs _ _ c hc
              _ = (c * ∑ i, phi i x ^ 2 + (∑ i, u i x ^ 2) / c) / 2 := by
                  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
                    ← Finset.sum_div]
          have hmp : m x * psi x ≤ K := by
            calc m x * psi x ≤ (I.S ^ 2 * t ^ 2) * (I.S ^ 2 * t ^ 2 / 2) :=
                  mul_le_mul hmx.2 hpx.2 hpx.1 (by positivity)
              _ = K := by rw [hKdef]; ring
          have hmp0 : 0 ≤ m x * psi x := mul_nonneg hmx.1 hpx.1
          rw [Real.norm_eq_abs,
            show m x * (∑ i, phi i x * u i x) * psi x = (m x * psi x) * ∑ i, phi i x * u i x by
              ring, abs_mul, abs_of_nonneg hmp0]
          exact mul_le_mul hmp hF (abs_nonneg _) hK
      _ = K * ((c * ∑ i, ∫ x, phi i x ^ 2 ∂μ + (∑ i, ∫ x, u i x ^ 2 ∂μ) / c) / 2) := by
          rw [integral_const_mul, integral_div, integral_add (hsA.const_mul c) (hsB.div_const c),
            integral_const_mul, integral_div, hiA, hiB]
      _ ≤ K * ((c * 3 + I.Mu * t ^ 2 / c) / 2) := by
          apply mul_le_mul_of_nonneg_left _ hK
          have h1 : c * ∑ i, ∫ x, phi i x ^ 2 ∂μ ≤ c * 3 := mul_le_mul_of_nonneg_left hA hc.le
          have h2 : (∑ i, ∫ x, u i x ^ 2 ∂μ) / c ≤ I.Mu * t ^ 2 / c :=
            div_le_div_of_nonneg_right hB hc.le
          linarith
      _ = (c * (3 * K) + K * I.Mu * t ^ 2 / c) / 2 := by ring
  have hs : 0 ≤ Real.sqrt (3 * K) := Real.sqrt_nonneg _
  have hG : 0 ≤ Real.sqrt (K * I.Mu) * t := mul_nonneg (Real.sqrt_nonneg _) ht
  have hs2 : Real.sqrt (3 * K) ^ 2 = 3 * K := Real.sq_sqrt (by positivity)
  have hG2 : (Real.sqrt (K * I.Mu) * t) ^ 2 = K * I.Mu * t ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hK hMu)]
  have hX := FormRow17.opt_le hs hG (fun c hc => by rw [hs2, hG2]; exact key c hc)
  have hsG : Real.sqrt (3 * K) * (Real.sqrt (K * I.Mu) * t) = K * Real.sqrt (3 * I.Mu) * t := by
    rw [← mul_assoc, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 3 * K)]
    have e : 3 * K * (K * I.Mu) = K ^ 2 * (3 * I.Mu) := by ring
    rw [e, Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK]
  rw [hsG] at hX
  have hq : QuarticBudgetMonotone.Inputs.q I 10 t = 2 * I.Lam * I.S ^ 4 * √(3 * I.Mu) * t := rfl
  rw [hq, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 4 * lam)]
  have hB0 : 0 ≤ K * Real.sqrt (3 * I.Mu) * t := mul_nonneg (mul_nonneg hK (Real.sqrt_nonneg _)) ht
  calc 4 * lam * |∫ x, m x * (∑ i, phi i x * u i x) * psi x ∂μ|
      ≤ 4 * lam * (K * Real.sqrt (3 * I.Mu) * t) := mul_le_mul_of_nonneg_left hX (by linarith)
    _ ≤ 4 * I.Lam * (K * Real.sqrt (3 * I.Mu) * t) :=
        mul_le_mul_of_nonneg_right (by linarith) hB0
    _ = t ^ 4 * (2 * I.Lam * I.S ^ 4 * √(3 * I.Mu) * t) := by rw [hKdef]; ring

/-- Row 12: `|2λ ∑ᵢ ∫ m uᵢ² ψ| ≤ t⁴ q₁₂`. -/
theorem row12_source (I : QuarticBudgetMonotone.Inputs) (t lam : ℝ)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ I.Lam) (hMu : 0 ≤ I.Mu)
    (u : Fin 3 → X → ℝ) (m psi : X → ℝ)
    (hm : ∀ᵐ x ∂μ, 0 ≤ m x ∧ m x ≤ I.S ^ 2 * t ^ 2)
    (hpsi : ∀ᵐ x ∂μ, 0 ≤ psi x ∧ psi x ≤ I.S ^ 2 * t ^ 2 / 2)
    (hu : ∀ i, Integrable (fun x => u i x ^ 2) μ)
    (hB : ∑ i, ∫ x, u i x ^ 2 ∂μ ≤ I.Mu * t ^ 2) :
    |2 * lam * ∑ i, ∫ x, m x * u i x ^ 2 * psi x ∂μ| ≤
      t ^ 4 * QuarticBudgetMonotone.Inputs.q I 11 t := by
  set K := I.S ^ 4 * t ^ 4 / 2 with hKdef
  have hK : 0 ≤ K := by positivity
  have hi : ∀ i, |∫ x, m x * u i x ^ 2 * psi x ∂μ| ≤ K * ∫ x, u i x ^ 2 ∂μ := by
    intro i
    calc |∫ x, m x * u i x ^ 2 * psi x ∂μ| = ‖∫ x, m x * u i x ^ 2 * psi x ∂μ‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖m x * u i x ^ 2 * psi x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, K * u i x ^ 2 ∂μ := by
          apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _)
            ((hu i).const_mul K)
          filter_upwards [hm, hpsi] with x hmx hpx
          have hmp : m x * psi x ≤ K := by
            calc m x * psi x ≤ (I.S ^ 2 * t ^ 2) * (I.S ^ 2 * t ^ 2 / 2) :=
                  mul_le_mul hmx.2 hpx.2 hpx.1 (by positivity)
              _ = K := by rw [hKdef]; ring
          have hmp0 : 0 ≤ m x * psi x := mul_nonneg hmx.1 hpx.1
          rw [Real.norm_eq_abs,
            show m x * u i x ^ 2 * psi x = (m x * psi x) * u i x ^ 2 by ring, abs_mul,
            abs_of_nonneg hmp0, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_right hmp (sq_nonneg _)
      _ = K * ∫ x, u i x ^ 2 ∂μ := integral_const_mul _ _
  have hsum : |∑ i, ∫ x, m x * u i x ^ 2 * psi x ∂μ| ≤ K * (I.Mu * t ^ 2) :=
    calc |∑ i, ∫ x, m x * u i x ^ 2 * psi x ∂μ| ≤ ∑ i, |∫ x, m x * u i x ^ 2 * psi x ∂μ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, K * ∫ x, u i x ^ 2 ∂μ := Finset.sum_le_sum fun i _ => hi i
      _ = K * ∑ i, ∫ x, u i x ^ 2 ∂μ := by rw [Finset.mul_sum]
      _ ≤ K * (I.Mu * t ^ 2) := mul_le_mul_of_nonneg_left hB hK
  have hq : QuarticBudgetMonotone.Inputs.q I 11 t = I.Lam * I.S ^ 4 * I.Mu * t ^ 2 := rfl
  rw [hq, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * lam)]
  have hB0 : 0 ≤ K * (I.Mu * t ^ 2) := mul_nonneg hK (mul_nonneg hMu (sq_nonneg t))
  calc 2 * lam * |∑ i, ∫ x, m x * u i x ^ 2 * psi x ∂μ|
      ≤ 2 * lam * (K * (I.Mu * t ^ 2)) := mul_le_mul_of_nonneg_left hsum (by linarith)
    _ ≤ 2 * I.Lam * (K * (I.Mu * t ^ 2)) := mul_le_mul_of_nonneg_right (by linarith) hB0
    _ = t ^ 4 * (I.Lam * I.S ^ 4 * I.Mu * t ^ 2) := by rw [hKdef]; ring

end Bolza.FormRows1112

run_cmd do
  for n in [``Bolza.FormRows1112.amgm_abs, ``Bolza.FormRows1112.row11_source,
      ``Bolza.FormRows1112.row12_source] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.FormRows1112.amgm_abs
#print axioms Bolza.FormRows1112.row11_source
#print axioms Bolza.FormRows1112.row12_source
