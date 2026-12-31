/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.FormEnergyRows

/-! Row 3 of the uniform quartic budget: the trial-to-true error `F(a, b)` (form level).

Polarization and the Gram correction give
`F(a,b)` for forms bounded by `aD₀ + bL²`, with
`F(a,b) = 2(a√R_φ Z + b√3 e) + aZ² + be² + e²/(1−e²)(aR_φ + 3b)`. It is used
as `R4lead_trial_to_true = F(2S⁴, 0)` (row 3) and
`Q3_trial_to_true = F(2S³, 0)` (in `ε₃'`).

The aligned frame is `κ · pᵢ` with `pᵢ = φ̂ᵢ − rᵢ` the projected trial, `s = ∑ M(rᵢ, rᵢ)` and
`κ = (1 − s/3)^{-1/2}` (the scalar Gram of the covariant frame, `FormCharacterFrame`). Then

    ∑ R(κpᵢ, κpᵢ) − ∑ R(φ̂ᵢ, φ̂ᵢ) = [∑ R(pᵢ,pᵢ) − ∑ R(φ̂ᵢ,φ̂ᵢ)] + (κ² − 1) ∑ R(pᵢ,pᵢ),

the bracket is `∑(R(r,r) − R(φ̂,r) − R(r,φ̂))` ("polarization"), bounded by Cauchy–Schwarz with
`∑D(φ̂) ≤ R_φ`, `∑M(φ̂) ≤ 3`, `∑D(r) ≤ Z²`, `∑M(r) = s ≤ e²`, and `κ² − 1 = (s/3)/(1 − s/3) ≤
e²/(1 − e²)` with `∑D(p) ≤ R_φ`, `∑M(p) ≤ 3` ("Gram correction").

* `cross_le`, `diag_le`: three-index Cauchy–Schwarz for a bilinear form with
  `|R(f,g)| ≤ a√(D f·D g) + b√(M f·M g)`.
* `gram_form_err`: the bound `F(a, b)` above, for any such bilinear form.
* `row3_source`: `a = 2(St)⁴`, `b = 0` (`R₄^lead ≤ 2k̄⁴ D₀`): bound `t⁴ · I.q 2 t` (literal row 3).

Not here: the actual `R₄^lead`, `D₀`, `M`, the frame facts (`∑D(φ̂) ≤ R_φ`, `∑D(p) ≤ ∑D(φ̂)`,
`∑D(r) ≤ Z²`, `s ≤ e²`) on the surface, and all numerical values. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.FormRow3
open QuarticBudgetMonotone

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (D M R : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)

/-- Cauchy–Schwarz over three indices for a form bounded by `a D + b M`. -/
theorem cross_le (hD : ∀ f, 0 ≤ D f f) (hM : ∀ f, 0 ≤ M f f) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (hR : ∀ f g, |R f g| ≤ a * (Real.sqrt (D f f) * Real.sqrt (D g g)) +
      b * (Real.sqrt (M f f) * Real.sqrt (M g g))) (f g : Fin 3 → E) :
    ∑ i, |R (f i) (g i)| ≤
      a * (Real.sqrt (∑ i, D (f i) (f i)) * Real.sqrt (∑ i, D (g i) (g i))) +
      b * (Real.sqrt (∑ i, M (f i) (f i)) * Real.sqrt (∑ i, M (g i) (g i))) := by
  calc ∑ i, |R (f i) (g i)|
      ≤ ∑ i, (a * (Real.sqrt (D (f i) (f i)) * Real.sqrt (D (g i) (g i))) +
          b * (Real.sqrt (M (f i) (f i)) * Real.sqrt (M (g i) (g i)))) :=
        Finset.sum_le_sum fun i _ => hR _ _
    _ = a * ∑ i, Real.sqrt (D (f i) (f i)) * Real.sqrt (D (g i) (g i)) +
        b * ∑ i, Real.sqrt (M (f i) (f i)) * Real.sqrt (M (g i) (g i)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (FormEnergyRows.sum_sqrt_cs D hD f g) ha)
        (mul_le_mul_of_nonneg_left (FormEnergyRows.sum_sqrt_cs M hM f g) hb)

theorem diag_le (hD : ∀ f, 0 ≤ D f f) (hM : ∀ f, 0 ≤ M f f) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (hR : ∀ f g, |R f g| ≤ a * (Real.sqrt (D f f) * Real.sqrt (D g g)) +
      b * (Real.sqrt (M f f) * Real.sqrt (M g g))) (f : Fin 3 → E) :
    ∑ i, |R (f i) (f i)| ≤ a * ∑ i, D (f i) (f i) + b * ∑ i, M (f i) (f i) := by
  have h := cross_le D M R hD hM ha hb hR f f
  rwa [Real.mul_self_sqrt (Finset.sum_nonneg fun i _ => hD _),
    Real.mul_self_sqrt (Finset.sum_nonneg fun i _ => hM _)] at h

/-- Polarization and the Gram correction: the bound `F(a, b)`. -/
theorem gram_form_err (hD : ∀ f, 0 ≤ D f f) (hM : ∀ f, 0 ≤ M f f) {a b Rp Z e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hZ : 0 ≤ Z) (he : 0 ≤ e) (he1 : e ^ 2 < 1)
    (hR : ∀ f g, |R f g| ≤ a * (Real.sqrt (D f f) * Real.sqrt (D g g)) +
      b * (Real.sqrt (M f f) * Real.sqrt (M g g)))
    (phat r : Fin 3 → E)
    (hDphi : ∑ i, D (phat i) (phat i) ≤ Rp) (hMphi : ∑ i, M (phat i) (phat i) ≤ 3)
    (hDp : ∑ i, D (phat i - r i) (phat i - r i) ≤ Rp)
    (hMp : ∑ i, M (phat i - r i) (phat i - r i) ≤ 3)
    (hDr : ∑ i, D (r i) (r i) ≤ Z ^ 2) (hs : ∑ i, M (r i) (r i) ≤ e ^ 2) :
    |∑ i, R ((Real.sqrt (1 - (∑ j, M (r j) (r j)) / 3))⁻¹ • (phat i - r i))
          ((Real.sqrt (1 - (∑ j, M (r j) (r j)) / 3))⁻¹ • (phat i - r i)) -
        ∑ i, R (phat i) (phat i)| ≤
      2 * (a * Real.sqrt Rp * Z + b * Real.sqrt 3 * e) + a * Z ^ 2 + b * e ^ 2 +
        e ^ 2 / (1 - e ^ 2) * (a * Rp + 3 * b) := by
  set s := ∑ j, M (r j) (r j) with hsdef
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ => hM _
  have hpos : 0 < 1 - s / 3 := by nlinarith
  have he1' : 0 < 1 - e ^ 2 := by linarith
  have hRp : 0 ≤ Rp := le_trans (Finset.sum_nonneg fun i _ => hD _) hDphi
  set κ := (Real.sqrt (1 - s / 3))⁻¹ with hκ
  have hκ2 : κ * κ = (1 - s / 3)⁻¹ := by
    rw [hκ, ← mul_inv, Real.mul_self_sqrt hpos.le]
  have hscale : ∀ i, R (κ • (phat i - r i)) (κ • (phat i - r i)) =
      κ * κ * R (phat i - r i) (phat i - r i) := by
    intro i
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hexp : ∀ i, R (phat i - r i) (phat i - r i) =
      R (phat i) (phat i) - R (phat i) (r i) - R (r i) (phat i) + R (r i) (r i) := by
    intro i
    simp only [map_sub, LinearMap.sub_apply]
    ring
  set P := ∑ i, R (phat i - r i) (phat i - r i) with hP
  have hsum : ∑ i, R (κ • (phat i - r i)) (κ • (phat i - r i)) = κ * κ * P := by
    rw [hP, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hscale i
  have hA : P - ∑ i, R (phat i) (phat i) =
      ∑ i, (R (r i) (r i) - R (phat i) (r i) - R (r i) (phat i)) := by
    rw [hP, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hexp i]; ring
  have hsqD : Real.sqrt (∑ i, D (r i) (r i)) ≤ Z :=
    (Real.sqrt_le_sqrt hDr).trans (Real.sqrt_sq hZ).le
  have hsqM : Real.sqrt (∑ i, M (r i) (r i)) ≤ e :=
    (Real.sqrt_le_sqrt hs).trans (Real.sqrt_sq he).le
  have hsqDphi : Real.sqrt (∑ i, D (phat i) (phat i)) ≤ Real.sqrt Rp := Real.sqrt_le_sqrt hDphi
  have hsqMphi : Real.sqrt (∑ i, M (phat i) (phat i)) ≤ Real.sqrt 3 := Real.sqrt_le_sqrt hMphi
  have hcrossD : Real.sqrt (∑ i, D (phat i) (phat i)) * Real.sqrt (∑ i, D (r i) (r i)) ≤
      Real.sqrt Rp * Z :=
    mul_le_mul hsqDphi hsqD (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hcrossM : Real.sqrt (∑ i, M (phat i) (phat i)) * Real.sqrt (∑ i, M (r i) (r i)) ≤
      Real.sqrt 3 * e :=
    mul_le_mul hsqMphi hsqM (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have c1 := cross_le D M R hD hM ha hb hR phat r
  have c2 := cross_le D M R hD hM ha hb hR r phat
  have d1 := diag_le D M R hD hM ha hb hR r
  have hc1 : ∑ i, |R (phat i) (r i)| ≤ a * Real.sqrt Rp * Z + b * Real.sqrt 3 * e := by
    have := add_le_add (mul_le_mul_of_nonneg_left hcrossD ha)
      (mul_le_mul_of_nonneg_left hcrossM hb)
    calc _ ≤ _ := c1
      _ ≤ a * (Real.sqrt Rp * Z) + b * (Real.sqrt 3 * e) := this
      _ = _ := by ring
  have hc2 : ∑ i, |R (r i) (phat i)| ≤ a * Real.sqrt Rp * Z + b * Real.sqrt 3 * e := by
    have := add_le_add (mul_le_mul_of_nonneg_left hcrossD ha)
      (mul_le_mul_of_nonneg_left hcrossM hb)
    calc _ ≤ _ := c2
      _ = a * (Real.sqrt (∑ i, D (phat i) (phat i)) * Real.sqrt (∑ i, D (r i) (r i))) +
          b * (Real.sqrt (∑ i, M (phat i) (phat i)) * Real.sqrt (∑ i, M (r i) (r i))) := by ring
      _ ≤ a * (Real.sqrt Rp * Z) + b * (Real.sqrt 3 * e) := this
      _ = _ := by ring
  have hd1 : ∑ i, |R (r i) (r i)| ≤ a * Z ^ 2 + b * e ^ 2 :=
    d1.trans (add_le_add (mul_le_mul_of_nonneg_left hDr ha) (mul_le_mul_of_nonneg_left hs hb))
  have hAbs : |P - ∑ i, R (phat i) (phat i)| ≤
      2 * (a * Real.sqrt Rp * Z + b * Real.sqrt 3 * e) + a * Z ^ 2 + b * e ^ 2 := by
    rw [hA]
    calc |∑ i, (R (r i) (r i) - R (phat i) (r i) - R (r i) (phat i))|
        ≤ ∑ i, |R (r i) (r i) - R (phat i) (r i) - R (r i) (phat i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (|R (r i) (r i)| + |R (phat i) (r i)| + |R (r i) (phat i)|) := by
          apply Finset.sum_le_sum
          intro i _
          set x := R (r i) (r i)
          set y := R (phat i) (r i)
          set z := R (r i) (phat i)
          cases abs_cases (x - y - z) <;> cases abs_cases x <;> cases abs_cases y <;>
            cases abs_cases z <;> linarith
      _ = ∑ i, |R (r i) (r i)| + ∑ i, |R (phat i) (r i)| + ∑ i, |R (r i) (phat i)| := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ (a * Z ^ 2 + b * e ^ 2) + (a * Real.sqrt Rp * Z + b * Real.sqrt 3 * e) +
          (a * Real.sqrt Rp * Z + b * Real.sqrt 3 * e) := add_le_add (add_le_add hd1 hc1) hc2
      _ = _ := by ring
  have hPabs : |P| ≤ a * Rp + 3 * b := by
    have dp := diag_le D M R hD hM ha hb hR (fun i => phat i - r i)
    calc |P| ≤ ∑ i, |R (phat i - r i) (phat i - r i)| := by
          rw [hP]; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := dp
      _ ≤ a * Rp + b * 3 :=
          add_le_add (mul_le_mul_of_nonneg_left hDp ha) (mul_le_mul_of_nonneg_left hMp hb)
      _ = a * Rp + 3 * b := by ring
  have hκm : κ * κ - 1 = (s / 3) / (1 - s / 3) := by
    have h1 : 1 - s / 3 ≠ 0 := hpos.ne'
    have h3 : (3 : ℝ) - s ≠ 0 := by linarith
    rw [hκ2]
    field_simp
    ring
  have hκ0 : 0 ≤ κ * κ - 1 := by
    rw [hκm]; exact div_nonneg (by linarith) hpos.le
  have hκle : κ * κ - 1 ≤ e ^ 2 / (1 - e ^ 2) := by
    rw [hκm, div_le_div_iff₀ hpos he1']
    nlinarith
  have hW : 0 ≤ a * Rp + 3 * b := by positivity
  rw [hsum]
  have hdecomp : κ * κ * P - ∑ i, R (phat i) (phat i) =
      (P - ∑ i, R (phat i) (phat i)) + (κ * κ - 1) * P := by ring
  rw [hdecomp]
  calc |(P - ∑ i, R (phat i) (phat i)) + (κ * κ - 1) * P|
      ≤ |P - ∑ i, R (phat i) (phat i)| + |(κ * κ - 1) * P| := abs_add_le _ _
    _ = |P - ∑ i, R (phat i) (phat i)| + (κ * κ - 1) * |P| := by
        rw [abs_mul, abs_of_nonneg hκ0]
    _ ≤ (2 * (a * Real.sqrt Rp * Z + b * Real.sqrt 3 * e) + a * Z ^ 2 + b * e ^ 2) +
        e ^ 2 / (1 - e ^ 2) * (a * Rp + 3 * b) := by
        apply add_le_add hAbs
        calc (κ * κ - 1) * |P| ≤ (κ * κ - 1) * (a * Rp + 3 * b) :=
              mul_le_mul_of_nonneg_left hPabs hκ0
          _ ≤ e ^ 2 / (1 - e ^ 2) * (a * Rp + 3 * b) := mul_le_mul_of_nonneg_right hκle hW

/-- Row 3: `R₄^lead` trial-to-true error, `a = 2(St)⁴`, `b = 0`: bound `t⁴ q₃`. -/
theorem row3_source (I : Inputs) (t : ℝ) (ht : 0 < t) (hS : 0 < I.S) (hZ : 0 ≤ I.Z)
    (he : 0 ≤ I.e) (he1 : I.e ^ 2 < 1)
    (hD : ∀ f, 0 ≤ D f f) (hM : ∀ f, 0 ≤ M f f)
    (hR : ∀ f g, |R f g| ≤ 2 * (I.S * t) ^ 4 * (Real.sqrt (D f f) * Real.sqrt (D g g)))
    (phat r : Fin 3 → E)
    (hDphi : ∑ i, D (phat i) (phat i) ≤ I.Rphi) (hMphi : ∑ i, M (phat i) (phat i) ≤ 3)
    (hDp : ∑ i, D (phat i - r i) (phat i - r i) ≤ I.Rphi)
    (hMp : ∑ i, M (phat i - r i) (phat i - r i) ≤ 3)
    (hDr : ∑ i, D (r i) (r i) ≤ I.Z ^ 2) (hs : ∑ i, M (r i) (r i) ≤ I.e ^ 2) :
    |∑ i, R ((Real.sqrt (1 - (∑ j, M (r j) (r j)) / 3))⁻¹ • (phat i - r i))
          ((Real.sqrt (1 - (∑ j, M (r j) (r j)) / 3))⁻¹ • (phat i - r i)) -
        ∑ i, R (phat i) (phat i)| ≤ t ^ 4 * Inputs.q I 2 t := by
  have ha : 0 ≤ 2 * (I.S * t) ^ 4 := by positivity
  have hR' : ∀ f g, |R f g| ≤ 2 * (I.S * t) ^ 4 * (Real.sqrt (D f f) * Real.sqrt (D g g)) +
      0 * (Real.sqrt (M f f) * Real.sqrt (M g g)) := fun f g => by
    rw [zero_mul, add_zero]; exact hR f g
  have h := gram_form_err D M R hD hM ha le_rfl hZ he he1 hR' phat r hDphi hMphi hDp hMp hDr hs
  have hq : Inputs.q I 2 t = I.F (2 * I.S ^ 4) 0 := rfl
  rw [hq]
  refine h.trans (le_of_eq ?_)
  unfold Inputs.F
  ring

end Bolza.FormRow3

run_cmd do
  for n in [``Bolza.FormRow3.cross_le, ``Bolza.FormRow3.diag_le,
      ``Bolza.FormRow3.gram_form_err, ``Bolza.FormRow3.row3_source] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.FormRow3.cross_le
#print axioms Bolza.FormRow3.diag_le
#print axioms Bolza.FormRow3.gram_form_err
#print axioms Bolza.FormRow3.row3_source
