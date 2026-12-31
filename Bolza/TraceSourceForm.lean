/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.TraceCubicSlope

/-! The Region II trace bound in the source form of `slots_uniform` (algebraic level).

Source: the uniform quartic budget and the Region II proof.
On the near-kernel sector the source bound is

  `N ≤ (3(τ X_s + α Y_s) + ε₂'(t)) t² + (b₃|ŷ| + ε₃'(t)) t³ + Q(t) t⁴`,

with `ε₃' = F(2S³,0) + e₃ + K_ψ + K_χ` and `Q = ∑_{j=1}^{18} q_j`. This is the kernel premise
of `T3NativeUniformMargin.slots_uniform` with `e2f = ε₂'`, `e3f = ε₃'`, `Qf = Q`.

* `sum18`, `q_low`: `Q(t)` is rows 1–12 plus rows 13–18 (`q 0 … q 11` and `q 12 … q 17`).
* `trace_source_form`: `TraceCubicSlope.trace_order_slope` with
  - the second-order slot `B₂ = 3t²(τX² + αY²)` (the form `second_from_quad` concludes with
    `X := X²`, `Y := Y²`);
  - the trial-to-true cubic difference `∑[Q₃(φᵢ) − Q₃(φ̂ᵢ)] ≤ t³F(2S³,0)` (premise `h3d`; the
    first `ε₃'` summand, `FormRow3.gram_form_err` with `a = 2S³`);
  - the quartic remainder (the O₄ group, `λ∑(Mm − 2Mψ)(uᵢ)` and the trial mass terms) at most
    `t⁴(q₁ + … + q₁₂)` (premise `h4`, rows 1–12 of the table);
  concludes the source form with `ε₂' = I.eps2`, `ε₃' = I.eps3`, `Q = I.Q`.
* `source_coefficients`: under `I.Valid r0`, the coefficient premises of `slots_uniform`:
  `ε₂'`, `ε₃'`, `Q` are monotone on `(0, r0]`, `0 ≤ ε₃'(r0)`, `0 ≤ Q(r0)`.
* `example_coefficients`: the example inputs at `r0 = 0.2483` (nonvacuous).

Not here: the premises `h3d`, `h4`, `hcub`, `hsecond` (their physical identifications and the
row-to-term assignment of the quartic remainder), the identification of the left side with the
kernel quantity of `slots_uniform` on the native frame, `X`, `Y` as the actual direction norms,
and all numerical values. Conditional on every listed premise. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.TraceSourceForm
open TraceQuadSlot MeasureTheory QuarticBudgetMonotone TraceCubicSlot TraceCubicSlope Set

/-- An eighteen-term sum split after the twelfth term. -/
theorem sum18 (f : Fin 18 → ℝ) :
    ∑ j, f j = (f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11) +
      (f 12 + f 13 + f 14 + f 15 + f 16 + f 17) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
  rfl

/-- `Q(t)` split into rows 1–12 and rows 13–18. -/
theorem q_low (I : Inputs) (t : ℝ) :
    I.Q t = (I.q 0 t + I.q 1 t + I.q 2 t + I.q 3 t + I.q 4 t + I.q 5 t + I.q 6 t + I.q 7 t +
      I.q 8 t + I.q 9 t + I.q 10 t + I.q 11 t) +
      (I.q 12 t + I.q 13 t + I.q 14 t + I.q 15 t + I.q 16 t + I.q 17 t) :=
  sum18 (fun j => I.q j t)

/-- The Region II trace bound in the source form `(3(τX² + αY²) + ε₂')t² + (b₃Y + ε₃')t³ +
Q t⁴`, from `trace_order_slope`, the trial-to-true cubic premise and the rows 1–12 premise. -/
theorem trace_source_form {V : Type*} [AddCommGroup V] [Module ℝ V]
    {Ev : Type*} [AddCommGroup Ev] [Module ℝ Ev]
    {Ef : Type*} [AddCommGroup Ef] [Module ℝ Ef] (B : Ev →ₗ[ℝ] Ev →ₗ[ℝ] ℝ)
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (D0 P M Mm Mψ Mg Mmψ : LinearMap.BilinForm ℝ V)
    (I : Inputs) (t lam : ℝ) (ht : 0 < t) (hS : 0 < I.S) (hk1 : I.S * t < 1)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ I.Lam) (hMu : 0 ≤ I.Mu)
    (Q1 : Ev →ₗ[ℝ] Ev →ₗ[ℝ] ℝ) (Qh : Ev → Ev → ℝ)
    (hQ1 : ∀ f g, |Q1 f g| ≤ 2 * (I.S * t) * (Real.sqrt (B f f) * Real.sqrt (B g g)))
    (hQh : ∀ f g, |Qh f g| ≤
      2 * (I.S * t) ^ 2 / (1 - I.S * t) * (Real.sqrt (B f f) * Real.sqrt (B g g)))
    (psi chi chiW : Ev) (hpsi : Real.sqrt (B psi psi) ≤ I.gpsi * t ^ 2)
    (hd : Real.sqrt (B (chi - chiW) (chi - chiW)) ≤ t * I.dW t / Real.sqrt 8)
    (hchi : Real.sqrt (B chi chi) ≤ I.gchi t)
    (m psiF chiF : X → ℝ) (hm : ∀ᵐ x ∂μ, 0 ≤ m x)
    (hpsiF : ∀ᵐ x ∂μ, 0 ≤ psiF x ∧ psiF x ≤ I.S ^ 2 * t ^ 2 / 2)
    (hchiF : ∀ᵐ x ∂μ, 0 ≤ chiF x) (hchii : Integrable chiF μ)
    (hmass : ∫ x, chiF x ∂μ ≤ (3 + t ^ 2 * I.Mu) / 2)
    (φ φh u : Fin 3 → V) (one : V) (hD0 : ∀ x y, D0 x y = D0 y x) (hM : ∀ x y, M x y = M y x)
    (hMg : ∀ x y, Mg x y = Mg y x) (heig : ∀ i v, D0 (φ i) v = lam * M (φ i) v)
    (hnorm : ∀ i, M (φ i) (φ i) = 1) (horth : ∀ i, M (φ i) (u i) = 0)
    (Jψ Bψχ E : ℝ) (hNK : ∑ i, (Mψ + Mg) (φh i + u i) (φh i + u i) = Jψ - Bψχ + E)
    (hJ : Jψ = ∑ i, (Mψ (φh i + u i) (φh i + u i) - Mmψ (φh i + u i) (φh i + u i)))
    (hB : Bψχ = Q1 psi chi + Qh psi chi +
      ∫ x, (I.csT t * (1 - m x) - 2) * psiF x * chiF x ∂μ)
    (hdpsi : 0 ≤ I.dpsi) (hrchi : 0 ≤ I.rchi)
    (R : Ef →ₗ[ℝ] Ev) (L2 : Ef → ℝ) (hR : ∀ v, Real.sqrt (B (R v) (R v)) ≤ L2 v / Real.sqrt 8)
    (mE WhatE Lψ Lχ : Ef) (ψt χt : Ev)
    (hψ : psi = R mE) (hχW : chiW = R WhatE) (hψt : R Lψ = ψt) (hχt : R Lχ = χt)
    (hg0 : Real.sqrt (B χt χt) ≤ I.g0)
    (hrW : L2 (WhatE - Lχ) ≤ I.rchi * Real.sqrt (4 * Real.pi))
    (hrψ : L2 (mE - Lψ) ≤ 2 * I.dpsi * t ^ 2 * Real.sqrt (4 * Real.pi))
    (h16 : -(2 * lam * E) ≤ t ^ 4 * Inputs.q I 15 t)
    (he2 : -(2 * lam * ∑ i, Mg (φ i - φh i) (φ i - φh i)) ≤ t ^ 2 * I.eps2 t)
    (he3 : -(4 * lam * ∑ i, Mg (φ i - φh i) (φh i)) ≤
      t ^ 3 * (4 * I.Lam * I.etap * Real.sqrt (3 * I.Pphi) * (I.p t / Real.sqrt (I.alpha t * I.beta t) + I.S ^ 3 * t / 2)))
    (h17 : -(4 * lam * ∑ i, Mg (φ i - φh i) (u i)) ≤ t ^ 4 * Inputs.q I 16 t)
    (h18 : lam * ∑ i, (M one (φ i + u i) - Mm one (φ i + u i) + 2 * (Mψ + Mg) one (φ i + u i)) ^ 2 /
        (M one one - Mm one one + 2 * (Mψ + Mg) one one) ≤ t ^ 4 * Inputs.q I 17 t)
    (Qa Qb Qc Rl Rr : LinearMap.BilinForm ℝ V) (hP : P = Qa + Qb + Qc + Rl + Rr)
    (ha : ∀ x y, Qa x y = Qa y x) (hb : ∀ x y, Qb x y = Qb y x)
    (hc : ∀ x y, Qc x y = Qc y x) (hl : ∀ x y, Rl x y = Rl y x)
    (hmS : ∀ x y, Mm x y = Mm y x) (hψS : ∀ x y, Mψ x y = Mψ y x)
    (hmψS : ∀ x y, Mmψ x y = Mmψ y x)
    (τ α X Y : ℝ) (hsecond : (∑ i, (Qb (φ i) (φ i) + 2 * Qa (φ i) (u i))) +
        lam * (∑ i, (Mm (φ i) (φ i) - 2 * Mψ (φ i) (φ i))) +
        (∑ i, (D0 (u i) (u i) - lam * M (u i) (u i))) ≤
        3 * (τ * X ^ 2 + α * Y ^ 2) * t ^ 2)
    (β : ℝ) (ys : Octahedral.Triple)
    (hQa : ∀ i j, Qa (φ i) (φ j) = Octahedral.splitting β ys i j)
    (hcross : ∑ i, (Mm - 2 • Mψ) (φ i) (u i) = 0)
    (hq2 : ∑ i, Qb (φ i) (u i) = 0)
    (A Bc b3 : ℝ) (xh yh : Fin 3 → ℝ) (hBc : 0 ≤ Bc) (hA : |A| ≤ 3 * Bc) (hb3 : 0 ≤ b3)
    (hBb : Bc ^ 2 ≤ 3 * b3 ^ 2) (hY : 0 ≤ Y) (hYy : Y ^ 2 = yh 0 ^ 2 + yh 1 ^ 2 + yh 2 ^ 2)
    (hunit : xh 0 ^ 2 + xh 1 ^ 2 + xh 2 ^ 2 + (yh 0 ^ 2 + yh 1 ^ 2 + yh 2 ^ 2) = 1)
    (hcub : (∑ i, Qc (φh i) (φh i)) + (∑ i, Qa (u i) (u i)) + 2 * lam * Q1 ψt χt =
      t ^ 3 * twoInv A Bc xh yh)
    (h3d : (∑ i, (Qc (φ i) (φ i) - Qc (φh i) (φh i))) ≤ t ^ 3 * I.F (2 * I.S ^ 3) 0)
    (h4 : ((∑ i, (Qb (u i) (u i) + 2 * Qc (φh i) (u i) + Rl (φh i) (φh i))) +
          2 * (∑ i, Qc (φ i - φh i) (u i)) +
          (∑ i, (Rl (φ i) (φ i) - Rl (φh i) (φh i))) +
          2 * (∑ i, Rl (φ i) (u i)) +
          (∑ i, Rl (u i) (u i)) +
          (∑ i, Rr (φ i + u i) (φ i + u i)) +
          (∑ i, Qc (u i) (u i))) +
        lam * (∑ i, (Mm (u i) (u i) - 2 * Mψ (u i) (u i))) +
        (2 * lam * (∑ i, Mmψ (φh i) (φh i)) + 4 * lam * (∑ i, Mmψ (φh i) (u i)) +
          2 * lam * (∑ i, Mmψ (u i) (u i))) ≤
      t ^ 4 * (I.q 0 t + I.q 1 t + I.q 2 t + I.q 3 t + I.q 4 t + I.q 5 t + I.q 6 t + I.q 7 t +
        I.q 8 t + I.q 9 t + I.q 10 t + I.q 11 t)) :
    (∑ i, (D0 (φ i + u i) (φ i + u i) + P (φ i + u i) (φ i + u i))) -
        lam * ((∑ i, (M (φ i + u i) (φ i + u i) - Mm (φ i + u i) (φ i + u i) +
            2 * (Mψ + Mg) (φ i + u i) (φ i + u i))) -
          ∑ i, (M one (φ i + u i) - Mm one (φ i + u i) + 2 * (Mψ + Mg) one (φ i + u i)) ^ 2 /
            (M one one - Mm one one + 2 * (Mψ + Mg) one one)) ≤
      (3 * (τ * X ^ 2 + α * Y ^ 2) + I.eps2 t) * t ^ 2 + (b3 * Y + I.eps3 t) * t ^ 3 +
        I.Q t * t ^ 4 := by
  have h := trace_order_slope B μ D0 P M Mm Mψ Mg Mmψ I t lam ht hS hk1 hlam0 hlam
    hMu Q1 Qh hQ1 hQh psi chi chiW hpsi hd hchi m psiF chiF hm hpsiF hchiF hchii hmass φ φh u one
    hD0 hM hMg heig hnorm horth Jψ Bψχ E hNK hJ hB hdpsi hrchi R L2 hR mE WhatE Lψ Lχ ψt χt hψ hχW
    hψt hχt hg0 hrW hrψ h16 he2 he3 h17 h18 Qa Qb Qc Rl Rr hP ha hb hc hl hmS hψS hmψS _ hsecond
    β ys hQa hcross hq2 A Bc b3 Y xh yh hBc hA hb3 hBb hY hYy hunit hcub
  rw [q_low I t]
  linarith

/-- The coefficient premises of `T3NativeUniformMargin.slots_uniform` for `ε₂'`, `ε₃'`, `Q`. -/
theorem source_coefficients (I : Inputs) {r0 : ℝ} (hV : I.Valid r0) :
    MonotoneOn I.eps2 (Ioc 0 r0) ∧ MonotoneOn I.eps3 (Ioc 0 r0) ∧
      MonotoneOn I.Q (Ioc 0 r0) ∧ 0 ≤ I.eps3 r0 ∧ 0 ≤ I.Q r0 := by
  obtain ⟨h2, h3, he3, -⟩ := Inputs.eps_endpoint hV
  have hr : r0 ∈ Ioc 0 r0 := ⟨hV.2.1, le_rfl⟩
  exact ⟨h2, h3, (Inputs.pm_Q hV).2, he3, (Inputs.pm_Q hV).1 r0 hr⟩

/-- Nonvacuous instance: the example inputs at `r0 = 0.2483`. -/
theorem example_coefficients :
    MonotoneOn exampleInputs.eps2 (Ioc 0 (2483 / 10000)) ∧
      MonotoneOn exampleInputs.eps3 (Ioc 0 (2483 / 10000)) ∧
      MonotoneOn exampleInputs.Q (Ioc 0 (2483 / 10000)) ∧
      0 ≤ exampleInputs.eps3 (2483 / 10000) ∧ 0 ≤ exampleInputs.Q (2483 / 10000) :=
  source_coefficients exampleInputs example_valid

end Bolza.TraceSourceForm

run_cmd do
  for n in [``Bolza.TraceSourceForm.sum18, ``Bolza.TraceSourceForm.q_low, ``Bolza.TraceSourceForm.trace_source_form,
      ``Bolza.TraceSourceForm.source_coefficients, ``Bolza.TraceSourceForm.example_coefficients] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.TraceSourceForm.sum18
#print axioms Bolza.TraceSourceForm.q_low
#print axioms Bolza.TraceSourceForm.trace_source_form
#print axioms Bolza.TraceSourceForm.source_coefficients
#print axioms Bolza.TraceSourceForm.example_coefficients
