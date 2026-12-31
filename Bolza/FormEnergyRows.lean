/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.QuarticBudgetMonotone

/-! Rows 2, 4, 5, 6, 10, 13 and 14 of the uniform quartic budget (form level).

The energy expansion and Cauchy–Schwarz give rows 2–6 and 10–12. Applying the linear/higher
energy perturbations gives rows 13–14.
The terms and their form bounds are as follows, with `k̄ = S t`:

* row 2 `Q3_phiu_trial_to_true`: `2∑Q₃(φᵢ − φ̂ᵢ, uᵢ)`, `|Q₃(f,g)| ≤ 2k̄³‖∇f‖‖∇g‖`,
  `(∑D₀(φ − φ̂))^{1/2} ≤ d_Φ`;
* row 4 `R4lead_phiu`: `2∑R₄^lead(φᵢ, uᵢ)`, `|R₄^lead(f,g)| ≤ 2k̄⁴‖∇f‖‖∇g‖`, `∑D₀(φᵢ) ≤ 3Λ_+`;
* row 5 `R4lead_uu`: `∑R₄^lead(uᵢ)`;
* row 6 `R4_rest`: `|R₄ − R₄^lead|(f) ≤ 2k̄⁵/(1 − k̄) D₀(f)` on `fᵢ = φᵢ + uᵢ`;
* row 10 `Q3_uu`: `∑Q₃(uᵢ)`;
* row 13 `B_Q1`: `2Λ Q₁(ψ, χ_f − χ_W)`, `|Q₁(f,g)| ≤ 2k̄‖∇f‖‖∇g‖`, `‖∇ψ‖ ≤ g_ψ t²`,
  `‖∇L₀⁻¹ r‖ ≤ ‖r‖/(2√2)`, `‖r‖ ≤ t d_W`;
* row 14 `B_Q234`: `2Λ (Q₂ + Q₃ + R₄)(ψ, χ_f)`, bound `2k̄²/(1 − k̄)`, `‖∇χ_f‖ ≤ g_χ`.

Here the energy `D₀(f) = B f f` is ANY nonnegative bilinear form `B`, and each perturbation
form is any function with the stated Cauchy–Schwarz bound. All bounds above are hypotheses.

- `sum_sqrt_cs`, `sum_form_le`, `sum_diag_le`: Cauchy–Schwarz over three frame indices.
- `energy_orth`: `B(φ + u, φ + u) = B(φ, φ) + B(u, u)` when `B` is symmetric and `B(φ, u) = 0`.
- `row2_source`, `row4_source`, `row5_source`, `row6_source`, `row10_source`, `row13_source`,
  `row14_source`: each term is at most `t⁴ q_j(t)` with the literal rows `Inputs.q I (j − 1)`.

Not here: the surface facts (the actual `Q₁, Q₂, Q₃, R₄, R₄^lead` of the energy expansion and their
form bounds, `D₀` as the Dirichlet energy, eigenfunction energies `∑D₀(φᵢ) ≤ 3Λ_+`, energy
orthogonality of `φᵢ` and `uᵢ`, the gradient bounds of `ψ`, `χ_f`, `χ_f − χ_W`), the place of the
terms in the expansion, rows 3 and 9, and all numerical values. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.FormEnergyRows

open QuarticBudgetMonotone

theorem sqrt_mul_sq {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    Real.sqrt (a * t ^ 2) = Real.sqrt a * t := by
  rw [Real.sqrt_mul ha, Real.sqrt_sq ht]

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)

/-- Cauchy–Schwarz for square roots of energies over three indices. -/
theorem sum_sqrt_cs (hB : ∀ f, 0 ≤ B f f) (f g : Fin 3 → E) :
    ∑ i, Real.sqrt (B (f i) (f i)) * Real.sqrt (B (g i) (g i)) ≤
      Real.sqrt (∑ i, B (f i) (f i)) * Real.sqrt (∑ i, B (g i) (g i)) := by
  have ef : ∀ i, Real.sqrt (B (f i) (f i)) ^ 2 = B (f i) (f i) := fun i => Real.sq_sqrt (hB _)
  have eg : ∀ i, Real.sqrt (B (g i) (g i)) ^ 2 = B (g i) (g i) := fun i => Real.sq_sqrt (hB _)
  have h1 : (∑ i, Real.sqrt (B (f i) (f i)) * Real.sqrt (B (g i) (g i))) ^ 2 ≤
      (∑ i, Real.sqrt (B (f i) (f i)) ^ 2) * ∑ i, Real.sqrt (B (g i) (g i)) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  simp only [ef, eg] at h1
  rw [← Real.sqrt_mul (Finset.sum_nonneg (fun i _ => hB (f i)))]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h1)

/-- A form with the Cauchy–Schwarz bound `c √B √B`, summed over three indices. -/
theorem sum_form_le (Q : E → E → ℝ) {c : ℝ} (hc : 0 ≤ c) (hB : ∀ f, 0 ≤ B f f)
    (hQ : ∀ f g, |Q f g| ≤ c * (Real.sqrt (B f f) * Real.sqrt (B g g))) (f g : Fin 3 → E) :
    |∑ i, Q (f i) (g i)| ≤
      c * (Real.sqrt (∑ i, B (f i) (f i)) * Real.sqrt (∑ i, B (g i) (g i))) := by
  calc |∑ i, Q (f i) (g i)| ≤ ∑ i, |Q (f i) (g i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, c * (Real.sqrt (B (f i) (f i)) * Real.sqrt (B (g i) (g i))) :=
        Finset.sum_le_sum (fun i _ => hQ _ _)
    _ = c * ∑ i, Real.sqrt (B (f i) (f i)) * Real.sqrt (B (g i) (g i)) := by
        rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_sqrt_cs B hB f g) hc

/-- The diagonal case: `|∑ Q(uᵢ, uᵢ)| ≤ c ∑ B(uᵢ, uᵢ)`. -/
theorem sum_diag_le (Q : E → E → ℝ) {c : ℝ} (hc : 0 ≤ c) (hB : ∀ f, 0 ≤ B f f)
    (hQ : ∀ f g, |Q f g| ≤ c * (Real.sqrt (B f f) * Real.sqrt (B g g))) (u : Fin 3 → E) :
    |∑ i, Q (u i) (u i)| ≤ c * ∑ i, B (u i) (u i) := by
  have h := sum_form_le B Q hc hB hQ u u
  rwa [Real.mul_self_sqrt (Finset.sum_nonneg (fun i _ => hB (u i)))] at h

/-- Energy orthogonality removes the cross term. -/
theorem energy_orth (hsymm : ∀ f g, B f g = B g f) (phi u : E) (horth : B phi u = 0) :
    B (phi + u) (phi + u) = B phi phi + B u u := by
  have h : B (phi + u) (phi + u) = B phi phi + B phi u + (B u phi + B u u) := by
    simp only [map_add, LinearMap.add_apply]
    ring
  rw [hsymm u phi, horth] at h
  linarith

/-- Row 2: `|2∑Q₃(aᵢ, uᵢ)| ≤ t⁴ q₂` for the frame error `aᵢ = φᵢ − φ̂ᵢ`. -/
theorem row2_source (I : Inputs) (t : ℝ) (ht : 0 < t) (hS : 0 < I.S) (hDu : 0 ≤ I.Du)
    (hB : ∀ f, 0 ≤ B f f) (Q3 : E → E → ℝ)
    (hQ : ∀ f g, |Q3 f g| ≤ 2 * (I.S * t) ^ 3 * (Real.sqrt (B f f) * Real.sqrt (B g g)))
    (a u : Fin 3 → E) (ha : Real.sqrt (∑ i, B (a i) (a i)) ≤ I.dPhi)
    (hu : ∑ i, B (u i) (u i) ≤ I.Du * t ^ 2) :
    |2 * ∑ i, Q3 (a i) (u i)| ≤ t ^ 4 * Inputs.q I 1 t := by
  have hst : 0 ≤ I.S * t := (mul_pos hS ht).le
  have hc : 0 ≤ 2 * (I.S * t) ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hst 3)
  have h1 := sum_form_le B Q3 hc hB hQ a u
  have hu' : Real.sqrt (∑ i, B (u i) (u i)) ≤ Real.sqrt I.Du * t := by
    rw [← sqrt_mul_sq hDu ht.le]
    exact Real.sqrt_le_sqrt hu
  have hq : Inputs.q I 1 t = 4 * I.S ^ 3 * I.dPhi * Real.sqrt I.Du := rfl
  rw [hq, abs_mul, abs_two]
  have hA0 : 0 ≤ Real.sqrt (∑ i, B (a i) (a i)) := Real.sqrt_nonneg _
  have hU0 : 0 ≤ Real.sqrt (∑ i, B (u i) (u i)) := Real.sqrt_nonneg _
  have hprod : Real.sqrt (∑ i, B (a i) (a i)) * Real.sqrt (∑ i, B (u i) (u i)) ≤
      I.dPhi * (Real.sqrt I.Du * t) := mul_le_mul ha hu' hU0 (hA0.trans ha)
  have h2 := mul_le_mul_of_nonneg_left hprod hc
  calc 2 * |∑ i, Q3 (a i) (u i)|
      ≤ 2 * (2 * (I.S * t) ^ 3 * (I.dPhi * (Real.sqrt I.Du * t))) := by linarith
    _ = t ^ 4 * (4 * I.S ^ 3 * I.dPhi * Real.sqrt I.Du) := by ring

/-- Row 4: `|2∑R₄^lead(φᵢ, uᵢ)| ≤ t⁴ q₄`. -/
theorem row4_source (I : Inputs) (t : ℝ) (ht : 0 < t) (hS : 0 < I.S) (hDu : 0 ≤ I.Du)
    (hLam : 0 ≤ I.Lam) (hB : ∀ f, 0 ≤ B f f) (R : E → E → ℝ)
    (hR : ∀ f g, |R f g| ≤ 2 * (I.S * t) ^ 4 * (Real.sqrt (B f f) * Real.sqrt (B g g)))
    (phi u : Fin 3 → E) (hphi : ∑ i, B (phi i) (phi i) ≤ 3 * I.Lam)
    (hu : ∑ i, B (u i) (u i) ≤ I.Du * t ^ 2) :
    |2 * ∑ i, R (phi i) (u i)| ≤ t ^ 4 * Inputs.q I 3 t := by
  have hst : 0 ≤ I.S * t := (mul_pos hS ht).le
  have hc : 0 ≤ 2 * (I.S * t) ^ 4 := mul_nonneg (by norm_num) (pow_nonneg hst 4)
  have h1 := sum_form_le B R hc hB hR phi u
  have hu' : Real.sqrt (∑ i, B (u i) (u i)) ≤ Real.sqrt I.Du * t := by
    rw [← sqrt_mul_sq hDu ht.le]
    exact Real.sqrt_le_sqrt hu
  have hp' : Real.sqrt (∑ i, B (phi i) (phi i)) ≤ Real.sqrt (3 * I.Lam) := Real.sqrt_le_sqrt hphi
  have hq : Inputs.q I 3 t = 4 * I.S ^ 4 * Real.sqrt (3 * I.Lam * I.Du) * t := rfl
  have hsq : Real.sqrt (3 * I.Lam * I.Du) = Real.sqrt (3 * I.Lam) * Real.sqrt I.Du :=
    Real.sqrt_mul (by linarith : (0 : ℝ) ≤ 3 * I.Lam) _
  rw [hq, hsq, abs_mul, abs_two]
  have hU0 : 0 ≤ Real.sqrt (∑ i, B (u i) (u i)) := Real.sqrt_nonneg _
  have hprod : Real.sqrt (∑ i, B (phi i) (phi i)) * Real.sqrt (∑ i, B (u i) (u i)) ≤
      Real.sqrt (3 * I.Lam) * (Real.sqrt I.Du * t) :=
    mul_le_mul hp' hu' hU0 (Real.sqrt_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left hprod hc
  calc 2 * |∑ i, R (phi i) (u i)|
      ≤ 2 * (2 * (I.S * t) ^ 4 * (Real.sqrt (3 * I.Lam) * (Real.sqrt I.Du * t))) := by linarith
    _ = t ^ 4 * (4 * I.S ^ 4 * (Real.sqrt (3 * I.Lam) * Real.sqrt I.Du) * t) := by ring

/-- Row 5: `|∑R₄^lead(uᵢ, uᵢ)| ≤ t⁴ q₅`. -/
theorem row5_source (I : Inputs) (t : ℝ) (ht : 0 < t) (hS : 0 < I.S)
    (hB : ∀ f, 0 ≤ B f f) (R : E → E → ℝ)
    (hR : ∀ f g, |R f g| ≤ 2 * (I.S * t) ^ 4 * (Real.sqrt (B f f) * Real.sqrt (B g g)))
    (u : Fin 3 → E) (hu : ∑ i, B (u i) (u i) ≤ I.Du * t ^ 2) :
    |∑ i, R (u i) (u i)| ≤ t ^ 4 * Inputs.q I 4 t := by
  have hst : 0 ≤ I.S * t := (mul_pos hS ht).le
  have hc : 0 ≤ 2 * (I.S * t) ^ 4 := mul_nonneg (by norm_num) (pow_nonneg hst 4)
  have h1 := sum_diag_le B R hc hB hR u
  have h2 := mul_le_mul_of_nonneg_left hu hc
  have hq : Inputs.q I 4 t = 2 * I.S ^ 4 * I.Du * t ^ 2 := rfl
  rw [hq]
  calc |∑ i, R (u i) (u i)| ≤ 2 * (I.S * t) ^ 4 * (I.Du * t ^ 2) := h1.trans h2
    _ = t ^ 4 * (2 * I.S ^ 4 * I.Du * t ^ 2) := by ring

/-- Row 10: `|∑Q₃(uᵢ, uᵢ)| ≤ t⁴ q₁₀`. -/
theorem row10_source (I : Inputs) (t : ℝ) (ht : 0 < t) (hS : 0 < I.S)
    (hB : ∀ f, 0 ≤ B f f) (Q3 : E → E → ℝ)
    (hQ : ∀ f g, |Q3 f g| ≤ 2 * (I.S * t) ^ 3 * (Real.sqrt (B f f) * Real.sqrt (B g g)))
    (u : Fin 3 → E) (hu : ∑ i, B (u i) (u i) ≤ I.Du * t ^ 2) :
    |∑ i, Q3 (u i) (u i)| ≤ t ^ 4 * Inputs.q I 9 t := by
  have hst : 0 ≤ I.S * t := (mul_pos hS ht).le
  have hc : 0 ≤ 2 * (I.S * t) ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hst 3)
  have h1 := sum_diag_le B Q3 hc hB hQ u
  have h2 := mul_le_mul_of_nonneg_left hu hc
  have hq : Inputs.q I 9 t = 2 * I.S ^ 3 * I.Du * t := rfl
  rw [hq]
  calc |∑ i, Q3 (u i) (u i)| ≤ 2 * (I.S * t) ^ 3 * (I.Du * t ^ 2) := h1.trans h2
    _ = t ^ 4 * (2 * I.S ^ 3 * I.Du * t) := by ring

/-- Row 6: `|∑(R₄ − R₄^lead)(φᵢ + uᵢ)| ≤ t⁴ q₆ = t⁴ R₅`, with energy orthogonality of `φᵢ, uᵢ`. -/
theorem row6_source (I : Inputs) (t : ℝ) (ht : 0 < t) (hS : 0 < I.S) (hk1 : I.S * t < 1)
    (hsymm : ∀ f g, B f g = B g f) (Rr : E → ℝ)
    (hR : ∀ f, |Rr f| ≤ 2 * (I.S * t) ^ 5 / (1 - I.S * t) * B f f)
    (phi u : Fin 3 → E) (horth : ∀ i, B (phi i) (u i) = 0)
    (hphi : ∑ i, B (phi i) (phi i) ≤ 3 * I.Lam) (hu : ∑ i, B (u i) (u i) ≤ I.Du * t ^ 2) :
    |∑ i, Rr (phi i + u i)| ≤ t ^ 4 * Inputs.q I 5 t := by
  have hd : 0 < 1 - I.S * t := by linarith
  have hst : 0 ≤ I.S * t := (mul_pos hS ht).le
  have hc : 0 ≤ 2 * (I.S * t) ^ 5 / (1 - I.S * t) :=
    div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hst 5)) hd.le
  have hsum : ∑ i, B (phi i + u i) (phi i + u i) =
      ∑ i, B (phi i) (phi i) + ∑ i, B (u i) (u i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => energy_orth B hsymm (phi i) (u i) (horth i))
  have h1 : |∑ i, Rr (phi i + u i)| ≤
      2 * (I.S * t) ^ 5 / (1 - I.S * t) * ∑ i, B (phi i + u i) (phi i + u i) := by
    calc |∑ i, Rr (phi i + u i)| ≤ ∑ i, |Rr (phi i + u i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, 2 * (I.S * t) ^ 5 / (1 - I.S * t) * B (phi i + u i) (phi i + u i) :=
          Finset.sum_le_sum (fun i _ => hR _)
      _ = _ := by rw [Finset.mul_sum]
  have h2 : ∑ i, B (phi i + u i) (phi i + u i) ≤ 3 * I.Lam + t ^ 2 * I.Du := by
    rw [hsum]; nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 hc
  have hq : Inputs.q I 5 t = 2 * I.S ^ 5 * t * (3 * I.Lam + t ^ 2 * I.Du) / (1 - I.S * t) := rfl
  rw [hq]
  have he : 2 * (I.S * t) ^ 5 / (1 - I.S * t) * (3 * I.Lam + t ^ 2 * I.Du) =
      t ^ 4 * (2 * I.S ^ 5 * t * (3 * I.Lam + t ^ 2 * I.Du) / (1 - I.S * t)) := by
    rw [mul_div_assoc', div_mul_eq_mul_div]
    congr 1
    ring
  linarith

/-- Row 13: `|2λ Q₁(ψ, χ_f − χ_W)| ≤ t⁴ q₁₃`. -/
theorem row13_source (I : Inputs) (t lam : ℝ) (ht : 0 < t) (hS : 0 < I.S)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ I.Lam) (Q1 : E → E → ℝ)
    (hQ : ∀ f g, |Q1 f g| ≤ 2 * (I.S * t) * (Real.sqrt (B f f) * Real.sqrt (B g g)))
    (psi d : E) (hpsi : Real.sqrt (B psi psi) ≤ I.gpsi * t ^ 2)
    (hd : Real.sqrt (B d d) ≤ t * I.dW t / Real.sqrt 8) :
    |2 * lam * Q1 psi d| ≤ t ^ 4 * Inputs.q I 12 t := by
  have hc : 0 ≤ 2 * (I.S * t) := mul_nonneg (by norm_num) (mul_pos hS ht).le
  have hd0 : 0 ≤ Real.sqrt (B d d) := Real.sqrt_nonneg _
  have hp0 : 0 ≤ Real.sqrt (B psi psi) := Real.sqrt_nonneg _
  have hprod : Real.sqrt (B psi psi) * Real.sqrt (B d d) ≤
      I.gpsi * t ^ 2 * (t * I.dW t / Real.sqrt 8) := mul_le_mul hpsi hd hd0 (hp0.trans hpsi)
  have hP0 : 0 ≤ I.gpsi * t ^ 2 * (t * I.dW t / Real.sqrt 8) :=
    (mul_nonneg hp0 hd0).trans hprod
  have h1 : |Q1 psi d| ≤ 2 * (I.S * t) * (I.gpsi * t ^ 2 * (t * I.dW t / Real.sqrt 8)) :=
    (hQ psi d).trans (mul_le_mul_of_nonneg_left hprod hc)
  have hq : Inputs.q I 12 t = 4 * I.Lam * I.S * I.gpsi * I.dW t / Real.sqrt 8 := rfl
  have hX : 0 ≤ 2 * (I.S * t) * (I.gpsi * t ^ 2 * (t * I.dW t / Real.sqrt 8)) :=
    mul_nonneg hc hP0
  rw [hq, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * lam)]
  calc 2 * lam * |Q1 psi d|
      ≤ 2 * lam * (2 * (I.S * t) * (I.gpsi * t ^ 2 * (t * I.dW t / Real.sqrt 8))) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
    _ ≤ 2 * I.Lam * (2 * (I.S * t) * (I.gpsi * t ^ 2 * (t * I.dW t / Real.sqrt 8))) :=
        mul_le_mul_of_nonneg_right (by linarith) hX
    _ = t ^ 4 * (4 * I.Lam * I.S * I.gpsi * I.dW t / Real.sqrt 8) := by ring

/-- Row 14: `|2λ (Q₂ + Q₃ + R₄)(ψ, χ_f)| ≤ t⁴ q₁₄`. -/
theorem row14_source (I : Inputs) (t lam : ℝ) (ht : 0 < t) (hS : 0 < I.S) (hk1 : I.S * t < 1)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ I.Lam) (Qh : E → E → ℝ)
    (hQ : ∀ f g, |Qh f g| ≤
      2 * (I.S * t) ^ 2 / (1 - I.S * t) * (Real.sqrt (B f f) * Real.sqrt (B g g)))
    (psi chi : E) (hpsi : Real.sqrt (B psi psi) ≤ I.gpsi * t ^ 2)
    (hchi : Real.sqrt (B chi chi) ≤ I.gchi t) :
    |2 * lam * Qh psi chi| ≤ t ^ 4 * Inputs.q I 13 t := by
  have hden : 0 < 1 - I.S * t := by linarith
  have hst : 0 ≤ I.S * t := (mul_pos hS ht).le
  have hc : 0 ≤ 2 * (I.S * t) ^ 2 / (1 - I.S * t) :=
    div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hst 2)) hden.le
  have hx0 : 0 ≤ Real.sqrt (B chi chi) := Real.sqrt_nonneg _
  have hp0 : 0 ≤ Real.sqrt (B psi psi) := Real.sqrt_nonneg _
  have hprod : Real.sqrt (B psi psi) * Real.sqrt (B chi chi) ≤ I.gpsi * t ^ 2 * I.gchi t :=
    mul_le_mul hpsi hchi hx0 (hp0.trans hpsi)
  have hP0 : 0 ≤ I.gpsi * t ^ 2 * I.gchi t := (mul_nonneg hp0 hx0).trans hprod
  have h1 : |Qh psi chi| ≤ 2 * (I.S * t) ^ 2 / (1 - I.S * t) * (I.gpsi * t ^ 2 * I.gchi t) :=
    (hQ psi chi).trans (mul_le_mul_of_nonneg_left hprod hc)
  have hq : Inputs.q I 13 t = 4 * I.Lam * I.S ^ 2 * I.gpsi * I.gchi t / (1 - I.S * t) := rfl
  have hX : 0 ≤ 2 * (I.S * t) ^ 2 / (1 - I.S * t) * (I.gpsi * t ^ 2 * I.gchi t) :=
    mul_nonneg hc hP0
  rw [hq, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * lam)]
  calc 2 * lam * |Qh psi chi|
      ≤ 2 * lam * (2 * (I.S * t) ^ 2 / (1 - I.S * t) * (I.gpsi * t ^ 2 * I.gchi t)) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
    _ ≤ 2 * I.Lam * (2 * (I.S * t) ^ 2 / (1 - I.S * t) * (I.gpsi * t ^ 2 * I.gchi t)) :=
        mul_le_mul_of_nonneg_right (by linarith) hX
    _ = t ^ 4 * (4 * I.Lam * I.S ^ 2 * I.gpsi * I.gchi t / (1 - I.S * t)) := by ring

end Bolza.FormEnergyRows

run_cmd do
  for n in [
    ``Bolza.FormEnergyRows.sum_sqrt_cs,
    ``Bolza.FormEnergyRows.sum_form_le,
    ``Bolza.FormEnergyRows.sum_diag_le,
    ``Bolza.FormEnergyRows.energy_orth,
    ``Bolza.FormEnergyRows.row2_source,
    ``Bolza.FormEnergyRows.row4_source,
    ``Bolza.FormEnergyRows.row5_source,
    ``Bolza.FormEnergyRows.row6_source,
    ``Bolza.FormEnergyRows.row10_source,
    ``Bolza.FormEnergyRows.row13_source,
    ``Bolza.FormEnergyRows.row14_source] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.FormEnergyRows.sum_sqrt_cs
#print axioms Bolza.FormEnergyRows.sum_form_le
#print axioms Bolza.FormEnergyRows.sum_diag_le
#print axioms Bolza.FormEnergyRows.energy_orth
#print axioms Bolza.FormEnergyRows.row2_source
#print axioms Bolza.FormEnergyRows.row4_source
#print axioms Bolza.FormEnergyRows.row5_source
#print axioms Bolza.FormEnergyRows.row6_source
#print axioms Bolza.FormEnergyRows.row10_source
#print axioms Bolza.FormEnergyRows.row13_source
#print axioms Bolza.FormEnergyRows.row14_source
