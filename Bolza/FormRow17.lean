/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.FormSchurMean

/-! Row 17 of the uniform quartic budget (measure level, with its form-level `L²` input).

The bound
`‖wh − ψ‖₂ ≤ T_ψ/√(αβ) + S³t⁴/β` and cancellation of the cubic give row 17 by
Cauchy–Schwarz, with `q₁₇ = 4Λ_+ η_p √U_u J₀` and `J₀ = p/√(αβ) + S³t/β`, `p = T_ψ/t³`.
The term is the corrector cross term of J:
`4Λ η' √(∑ sup uᵢ²) ‖w h − ψ‖`. With `aᵢ = φᵢ − φ̂ᵢ`
(frame error, `∑ ‖aᵢ‖₂² ≤ η_p²`), correctors `uᵢ` (`∑ uᵢ² ≤ U_u t²` pointwise) and
`g = w h − ψ`, the term is `2λ ∫ (2 ∑ aᵢ uᵢ) g`.

- `opt_le` (scalar): `X ≤ (c s² + G²/c)/2` for every `c > 0` gives `X ≤ s G`.
- `integral_cs`: `|∫ (∑ aᵢ uᵢ) g| ≤ √U η G` from `∑ uᵢ² ≤ U` a.e., `∑ ∫ aᵢ² ≤ η²`,
  `∫ g² ≤ G²` (pointwise Cauchy–Schwarz and AM–GM; no integrability of the product is assumed).
- `J0_mul`: `t³ J₀(t) = T_ψ(t)/√(αβ) + S³t⁴/β` for `t > 0`.
- `wh_sub_psi_J0` (form level): `FormSchurMean.wh_sub_psi` with `T = T_ψ`, `K = (St)²`,
  `‖m‖ ≤ S t²` gives `‖w·h − ψ‖ ≤ t³ J₀(t)`.
- `row17_source`: `|2λ ∫ (2 ∑ aᵢ uᵢ) g| ≤ t⁴ q₁₇(t)`, the literal row `Inputs.q I 16`.

Not here: the identification of `g` with the actual `w h − ψ` in `L²(X_B)` (the abstract `H` of
`FormSchurMean` is not instantiated), the frame error `∑ ‖φᵢ − φ̂ᵢ‖₂² ≤ η_p²` (polar alignment),
the cubic cancellation that leaves only this cross term at order `t⁴`, the place of the term in
`N`, and all numerical values. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.FormRow17
open MeasureTheory

/-- Optimizing the AM–GM parameter. -/
theorem opt_le {X s G : ℝ} (hs : 0 ≤ s) (hG : 0 ≤ G)
    (h : ∀ c : ℝ, 0 < c → X ≤ (c * s ^ 2 + G ^ 2 / c) / 2) : X ≤ s * G := by
  rcases hs.eq_or_lt with hs0 | hsp
  · subst hs0
    rw [zero_mul]
    by_contra hX'
    have hX := not_le.mp hX'
    have hc : 0 < G ^ 2 / X + 1 := by positivity
    have h1 := h (G ^ 2 / X + 1) hc
    have e : G ^ 2 / (G ^ 2 / X + 1) = G ^ 2 * X / (G ^ 2 + X) := by
      field_simp
    have h2 : G ^ 2 * X / (G ^ 2 + X) < 2 * X := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    rw [e] at h1
    nlinarith
  rcases hG.eq_or_lt with hG0 | hGp
  · subst hG0
    rw [mul_zero]
    by_contra hX'
    have hX := not_le.mp hX'
    have hc : 0 < X / (s ^ 2 + 1) := by positivity
    have h1 := h (X / (s ^ 2 + 1)) hc
    have e : X / (s ^ 2 + 1) * s ^ 2 = X * s ^ 2 / (s ^ 2 + 1) := by ring
    have h2 : X * s ^ 2 / (s ^ 2 + 1) < X := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    have h3 : (0 : ℝ) ^ 2 / (X / (s ^ 2 + 1)) = 0 := by simp
    rw [h3, e] at h1
    linarith
  · have h1 := h (G / s) (div_pos hGp hsp)
    have e : (G / s * s ^ 2 + G ^ 2 / (G / s)) / 2 = s * G := by
      field_simp
      ring
    rwa [e] at h1

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Cauchy–Schwarz for `∫ (∑ aᵢ uᵢ) g` with a pointwise bound on `∑ uᵢ²`. -/
theorem integral_cs {n : Type*} [Fintype n] (a u : n → X → ℝ) (g : X → ℝ) (U η G : ℝ)
    (hU : 0 ≤ U) (hη : 0 ≤ η) (hG : 0 ≤ G) (hu : ∀ᵐ x ∂μ, ∑ i, u i x ^ 2 ≤ U)
    (ha : ∀ i, Integrable (fun x => a i x ^ 2) μ) (hg : Integrable (fun x => g x ^ 2) μ)
    (hA : ∑ i, ∫ x, a i x ^ 2 ∂μ ≤ η ^ 2) (hB : ∫ x, g x ^ 2 ∂μ ≤ G ^ 2) :
    |∫ x, (∑ i, a i x * u i x) * g x ∂μ| ≤ Real.sqrt U * η * G := by
  have hsum : Integrable (fun x => ∑ i, a i x ^ 2) μ := integrable_finsetSum _ fun i _ => ha i
  have hsumint : ∫ x, ∑ i, a i x ^ 2 ∂μ = ∑ i, ∫ x, a i x ^ 2 ∂μ :=
    integral_finsetSum _ fun i _ => ha i
  have key : ∀ c : ℝ, 0 < c → |∫ x, (∑ i, a i x * u i x) * g x ∂μ| ≤
      (c * (Real.sqrt U * η) ^ 2 + G ^ 2 / c) / 2 := by
    intro c hc
    have hmaj : Integrable (fun x => (c * U * ∑ i, a i x ^ 2 + g x ^ 2 / c) / 2) μ :=
      ((hsum.const_mul (c * U)).add (hg.div_const c)).div_const 2
    calc |∫ x, (∑ i, a i x * u i x) * g x ∂μ|
        = ‖∫ x, (∑ i, a i x * u i x) * g x ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖(∑ i, a i x * u i x) * g x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, (c * U * ∑ i, a i x ^ 2 + g x ^ 2 / c) / 2 ∂μ := by
          apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _) hmaj
          filter_upwards [hu] with x hx
          set F := ∑ i, a i x * u i x
          set A := ∑ i, a i x ^ 2
          have hcs : F ^ 2 ≤ A * ∑ i, u i x ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
          have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg _
          have hF2 : F ^ 2 ≤ U * A := by nlinarith
          rw [Real.norm_eq_abs, abs_mul]
          have hgm : |F| * |g x| ≤ (c * F ^ 2 + g x ^ 2 / c) / 2 := by
            have hc0 : c ≠ 0 := hc.ne'
            have h0 := sq_nonneg (c * |F| - |g x|)
            have e : (c * |F| - |g x|) ^ 2 =
                c ^ 2 * F ^ 2 - 2 * c * (|F| * |g x|) + g x ^ 2 := by
              rw [sub_sq, mul_pow, sq_abs, sq_abs]; ring
            rw [e] at h0
            have e2 : c * ((c * F ^ 2 + g x ^ 2 / c) / 2) = (c ^ 2 * F ^ 2 + g x ^ 2) / 2 := by
              field_simp
            have h1 : c * (|F| * |g x|) ≤ c * ((c * F ^ 2 + g x ^ 2 / c) / 2) := by
              rw [e2]; linarith
            exact le_of_mul_le_mul_left h1 hc
          calc |F| * |g x| ≤ (c * F ^ 2 + g x ^ 2 / c) / 2 := hgm
            _ ≤ (c * U * A + g x ^ 2 / c) / 2 := by nlinarith
      _ = (c * U * ∑ i, ∫ x, a i x ^ 2 ∂μ + (∫ x, g x ^ 2 ∂μ) / c) / 2 := by
          rw [integral_div, integral_add (hsum.const_mul _) (hg.div_const c),
            integral_const_mul, integral_div, hsumint]
      _ ≤ (c * (Real.sqrt U * η) ^ 2 + G ^ 2 / c) / 2 := by
          rw [mul_pow, Real.sq_sqrt hU]
          have h1 : c * U * ∑ i, ∫ x, a i x ^ 2 ∂μ ≤ c * (U * η ^ 2) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hA hU) hc.le
          have h2 : (∫ x, g x ^ 2 ∂μ) / c ≤ G ^ 2 / c := div_le_div_of_nonneg_right hB hc.le
          linarith
  exact opt_le (mul_nonneg (Real.sqrt_nonneg _) hη) hG key

/-- `t³ J₀ = T_ψ/√(αβ) + S³ t⁴/β`. -/
theorem J0_mul (I : QuarticBudgetMonotone.Inputs) (t : ℝ) (ht : 0 < t) :
    t ^ 3 * I.J0 t = I.Tpsi t / Real.sqrt (I.alpha t * I.beta t) +
      I.S ^ 3 * t ^ 4 / I.beta t := by
  unfold QuarticBudgetMonotone.Inputs.J0 QuarticBudgetMonotone.Inputs.p
  have ht3 : t ^ 3 * (t ^ 3)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  linear_combination (I.Tpsi t / Real.sqrt (I.alpha t * I.beta t)) * ht3

/-- Row 17's `L²` input in source form: `‖w·h − ψ‖ ≤ t³ J₀(t)`. -/
theorem wh_sub_psi_J0 {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (I : QuarticBudgetMonotone.Inputs) (t : ℝ)
    (ht : 0 < t) (hk1 : I.k t < 1) (hS : 0 < I.S) (ι : V →L[ℝ] H) (Mm : H →L[ℝ] H)
    (hK : ∀ x, ‖Mm x‖ ≤ I.k t ^ 2 * ‖x‖) (A : V →L[ℝ] V →L[ℝ] ℝ)
    (hα : ∀ v, I.alpha t * ‖v‖ ^ 2 ≤ A v v) (hβ : ∀ v, I.beta t * ‖ι v‖ ^ 2 ≤ A v v)
    (m : H) (hm : ‖m‖ ≤ I.S * t ^ 2) (ψ h : V) (hψ : ∀ v, inner ℝ ψ v = inner ℝ m (ι v))
    (hh : ∀ v, A h v = inner ℝ m (ι v)) (hT0 : 0 ≤ I.Tpsi t)
    (hT : ∀ x, |A ψ x - inner ℝ ψ x| ≤ I.Tpsi t * ‖x‖) :
    ‖(ι h - Mm (ι h)) - ι ψ‖ ≤ t ^ 3 * I.J0 t := by
  have hk0 : 0 < I.k t := mul_pos hS ht
  have hs0 : 0 < I.k t ^ 2 := by positivity
  have hs1 : I.k t ^ 2 < 1 := by nlinarith
  have hα0 : 0 < I.alpha t := by
    unfold QuarticBudgetMonotone.Inputs.alpha; exact div_pos (by linarith) (by linarith)
  have hβ0 : 0 < I.beta t := QuarticBudgetMonotone.betaS_pos hs0 hs1
  have h1 := FormSchurMean.wh_sub_psi ι Mm (I.k t ^ 2) hs0.le hK A (I.alpha t) (I.beta t) hα0
    hβ0 hα hβ m ψ h hψ hh (I.Tpsi t) hT0 hT
  rw [J0_mul I t ht]
  refine h1.trans (add_le_add le_rfl ?_)
  apply div_le_div_of_nonneg_right _ hβ0.le
  unfold QuarticBudgetMonotone.Inputs.k
  have e : (I.S * t) ^ 2 * (I.S * t ^ 2) = I.S ^ 3 * t ^ 4 := by ring
  rw [← e]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

/-- Row 17: the corrector cross term of `J`. -/
theorem row17_source {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (I : QuarticBudgetMonotone.Inputs) (t lam : ℝ) (ht : 0 < t) (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ I.Lam) (hUu : 0 ≤ I.Uu) (hη : 0 ≤ I.etap) (hJ : 0 ≤ I.J0 t)
    (a u : Fin 3 → X → ℝ) (g : X → ℝ) (hu : ∀ᵐ x ∂μ, ∑ i, u i x ^ 2 ≤ I.Uu * t ^ 2)
    (ha : ∀ i, Integrable (fun x => a i x ^ 2) μ) (hg : Integrable (fun x => g x ^ 2) μ)
    (hA : ∑ i, ∫ x, a i x ^ 2 ∂μ ≤ I.etap ^ 2) (hB : ∫ x, g x ^ 2 ∂μ ≤ (t ^ 3 * I.J0 t) ^ 2) :
    |2 * lam * ∫ x, (2 * ∑ i, a i x * u i x) * g x ∂μ| ≤
      t ^ 4 * QuarticBudgetMonotone.Inputs.q I 16 t := by
  have hG : 0 ≤ t ^ 3 * I.J0 t := mul_nonneg (by positivity) hJ
  have hcs := integral_cs μ a u g (I.Uu * t ^ 2) I.etap (t ^ 3 * I.J0 t)
    (mul_nonneg hUu (sq_nonneg t)) hη hG hu ha hg hA hB
  have e1 : ∫ x, (2 * ∑ i, a i x * u i x) * g x ∂μ =
      2 * ∫ x, (∑ i, a i x * u i x) * g x ∂μ := by
    rw [← integral_const_mul]; congr 1; ext x; ring
  have hsq : Real.sqrt (I.Uu * t ^ 2) = Real.sqrt I.Uu * t := by
    rw [Real.sqrt_mul hUu, Real.sqrt_sq ht.le]
  rw [hsq] at hcs
  have hq : QuarticBudgetMonotone.Inputs.q I 16 t =
      4 * I.Lam * I.etap * Real.sqrt I.Uu * I.J0 t := rfl
  rw [hq, e1, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * lam), abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hB0 : 0 ≤ Real.sqrt I.Uu * t * I.etap * (t ^ 3 * I.J0 t) := by
    have := Real.sqrt_nonneg I.Uu
    positivity
  calc 2 * lam * (2 * |∫ x, (∑ i, a i x * u i x) * g x ∂μ|)
      ≤ 2 * lam * (2 * (Real.sqrt I.Uu * t * I.etap * (t ^ 3 * I.J0 t))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (by norm_num)) (by linarith)
    _ ≤ 2 * I.Lam * (2 * (Real.sqrt I.Uu * t * I.etap * (t ^ 3 * I.J0 t))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = t ^ 4 * (4 * I.Lam * I.etap * Real.sqrt I.Uu * I.J0 t) := by ring

end Bolza.FormRow17

run_cmd do
  for n in [``Bolza.FormRow17.opt_le, ``Bolza.FormRow17.integral_cs, ``Bolza.FormRow17.J0_mul,
      ``Bolza.FormRow17.wh_sub_psi_J0, ``Bolza.FormRow17.row17_source] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.FormRow17.opt_le
#print axioms Bolza.FormRow17.integral_cs
#print axioms Bolza.FormRow17.J0_mul
#print axioms Bolza.FormRow17.wh_sub_psi_J0
#print axioms Bolza.FormRow17.row17_source
