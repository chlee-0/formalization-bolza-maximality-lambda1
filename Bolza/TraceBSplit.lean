/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.TraceJGroup
public import Bolza.FormEnergyRows
public import Bolza.FormRow15

/-! The form-perturbation term `2λBψχ` of the trace numerator: split and upper bound.

Setting: `ℬ = 𝒜 − a₀`, `𝒜(u,v) = E_ν(u,v) + c_s ∫ w u v`, `a₀ = D₀ + 2⟨·,·⟩`, `w = 1 − m`,
so `ℬ(ψ,χ) = Q₁(ψ,χ) + (Q₂ + Q₃ + R₄)(ψ,χ) + ∫ (c_s w − 2) ψ χ`. With the trial load `χ_W`:
`Q₁(ψ,χ) = Q₁(ψ,χ_W) + Q₁(ψ,χ − χ_W)`. Rows 13–15 of the assembler (`B_Q1`, `B_Q234`, `B_mass`)
bound the last three pieces; `2λQ₁(ψ,χ_W)` is left for the lower-order (cubic) terms.

* `b_bound`: `2λℬ(ψ,χ) ≤ 2λQ₁(ψ,χ_W) + t⁴(q₁₃ + q₁₄ + q₁₅)` from `FormEnergyRows.row13_source`,
  `row14_source` and `FormRow15.row15_source`, under their hypotheses, the additivity of `Q₁` in
  the second argument and the decomposition `hB` of `ℬ(ψ,χ)`. Rows 13 and 14 are two-sided,
  row 15 is one-sided (upper), so the result is an UPPER bound, the direction `N` needs.
* `trace_b_bound`: `TraceJGroup.trace_grouped` with `2λBψχ` replaced by this bound (`≤`).

Not here: that the abstract forms are the actual surface ones (the decomposition `hB`, the energy
norm `B`, the pointwise facts `m, ψ, χ ≥ 0`, `ψ ≤ S²t²/2`, `∫χ ≤ (3 + t²M_u)/2`, and the
identification of the vector `ψ, χ` with the functions `psiF, chiF`), the cubic routing of
`2λQ₁(ψ,χ_W)`, and all numerical values. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.TraceBSplit
open MeasureTheory QuarticBudgetMonotone

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {Ev : Type*} [AddCommGroup Ev] [Module ℝ Ev] (B : Ev →ₗ[ℝ] Ev →ₗ[ℝ] ℝ)
  {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- `2λℬ(ψ,χ) ≤ 2λQ₁(ψ,χ_W) + t⁴(q₁₃ + q₁₄ + q₁₅)` (rows 13–15). -/
theorem b_bound (I : Inputs) (t lam : ℝ) (ht : 0 < t) (hS : 0 < I.S) (hk1 : I.S * t < 1)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ I.Lam) (hMu : 0 ≤ I.Mu)
    (Q1 Qh : Ev → Ev → ℝ)
    (hQ1 : ∀ f g, |Q1 f g| ≤ 2 * (I.S * t) * (Real.sqrt (B f f) * Real.sqrt (B g g)))
    (hQh : ∀ f g, |Qh f g| ≤
      2 * (I.S * t) ^ 2 / (1 - I.S * t) * (Real.sqrt (B f f) * Real.sqrt (B g g)))
    (psi chi chiW : Ev) (hpsi : Real.sqrt (B psi psi) ≤ I.gpsi * t ^ 2)
    (hd : Real.sqrt (B (chi - chiW) (chi - chiW)) ≤ t * I.dW t / Real.sqrt 8)
    (hchi : Real.sqrt (B chi chi) ≤ I.gchi t)
    (m psiF chiF : X → ℝ) (hm : ∀ᵐ x ∂μ, 0 ≤ m x)
    (hpsiF : ∀ᵐ x ∂μ, 0 ≤ psiF x ∧ psiF x ≤ I.S ^ 2 * t ^ 2 / 2)
    (hchiF : ∀ᵐ x ∂μ, 0 ≤ chiF x) (hchii : Integrable chiF μ)
    (hmass : ∫ x, chiF x ∂μ ≤ (3 + t ^ 2 * I.Mu) / 2) (Bψχ : ℝ)
    (hQ1add : Q1 psi chi = Q1 psi chiW + Q1 psi (chi - chiW))
    (hB : Bψχ = Q1 psi chi + Qh psi chi +
      ∫ x, (I.csT t * (1 - m x) - 2) * psiF x * chiF x ∂μ) :
    2 * lam * Bψχ ≤
      2 * lam * Q1 psi chiW + t ^ 4 * (Inputs.q I 12 t + Inputs.q I 13 t + Inputs.q I 14 t) := by
  have h13 := FormEnergyRows.row13_source B I t lam ht hS hlam0 hlam Q1 hQ1 psi (chi - chiW)
    hpsi hd
  have h14 := FormEnergyRows.row14_source B I t lam ht hS hk1 hlam0 hlam Qh hQh psi chi hpsi hchi
  have h15 := FormRow15.row15_source μ I t lam ht hS hk1 hlam0 hlam hMu m psiF chiF hm hpsiF
    hchiF hchii hmass
  have a13 := le_abs_self (2 * lam * Q1 psi (chi - chiW))
  have a14 := le_abs_self (2 * lam * Qh psi chi)
  have hsplit : 2 * lam * Bψχ = 2 * lam * Q1 psi chiW + 2 * lam * Q1 psi (chi - chiW) +
      2 * lam * Qh psi chi +
      2 * lam * ∫ x, (I.csT t * (1 - m x) - 2) * psiF x * chiF x ∂μ := by
    rw [hB, hQ1add]
    ring
  have hq : t ^ 4 * (Inputs.q I 12 t + Inputs.q I 13 t + Inputs.q I 14 t) =
      t ^ 4 * Inputs.q I 12 t + t ^ 4 * Inputs.q I 13 t + t ^ 4 * Inputs.q I 14 t := by ring
  rw [hsplit, hq]
  linarith

/-- `TraceJGroup.trace_grouped` with `2λBψχ` bounded by rows 13–15. -/
theorem trace_b_bound (D0 P M Mm Mψ Mg Mmψ : LinearMap.BilinForm ℝ V)
    (I : Inputs) (t lam : ℝ) (ht : 0 < t) (hS : 0 < I.S) (hk1 : I.S * t < 1)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ I.Lam) (hMu : 0 ≤ I.Mu)
    (Q1 Qh : Ev → Ev → ℝ)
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
    (hQ1add : Q1 psi chi = Q1 psi chiW + Q1 psi (chi - chiW))
    (hB : Bψχ = Q1 psi chi + Qh psi chi +
      ∫ x, (I.csT t * (1 - m x) - 2) * psiF x * chiF x ∂μ) :
    (∑ i, (D0 (φ i + u i) (φ i + u i) + P (φ i + u i) (φ i + u i))) -
        lam * ((∑ i, (M (φ i + u i) (φ i + u i) - Mm (φ i + u i) (φ i + u i) +
            2 * (Mψ + Mg) (φ i + u i) (φ i + u i))) -
          ∑ i, (M one (φ i + u i) - Mm one (φ i + u i) + 2 * (Mψ + Mg) one (φ i + u i)) ^ 2 /
            (M one one - Mm one one + 2 * (Mψ + Mg) one one)) ≤
      (∑ i, (D0 (u i) (u i) - lam * M (u i) (u i))) + (∑ i, P (φ i + u i) (φ i + u i)) +
        lam * (∑ i, (Mm (φ i + u i) (φ i + u i) - 2 * Mψ (φ i + u i) (φ i + u i))) +
        2 * lam * (∑ i, Mmψ (φh i + u i) (φh i + u i)) +
        (2 * lam * Q1 psi chiW +
          t ^ 4 * (Inputs.q I 12 t + Inputs.q I 13 t + Inputs.q I 14 t)) - 2 * lam * E -
        2 * lam * ∑ i, Mg (φ i - φh i) (φ i - φh i) -
        4 * lam * ∑ i, Mg (φ i - φh i) (φh i) - 4 * lam * ∑ i, Mg (φ i - φh i) (u i) +
        lam * ∑ i, (M one (φ i + u i) - Mm one (φ i + u i) + 2 * (Mψ + Mg) one (φ i + u i)) ^ 2 /
            (M one one - Mm one one + 2 * (Mψ + Mg) one one)  := by
  have hg := TraceJGroup.trace_grouped D0 P M Mm Mψ Mg Mmψ lam φ φh u one hD0 hM hMg heig hnorm
    horth Jψ Bψχ E hNK hJ
  have hb := b_bound B μ I t lam ht hS hk1 hlam0 hlam hMu Q1 Qh hQ1 hQh psi chi chiW hpsi hd hchi
    m psiF chiF hm hpsiF hchiF hchii hmass Bψχ hQ1add hB
  rw [hg]
  linarith

end Bolza.TraceBSplit

run_cmd do
  for n in [``Bolza.TraceBSplit.b_bound, ``Bolza.TraceBSplit.trace_b_bound] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.TraceBSplit.b_bound
#print axioms Bolza.TraceBSplit.trace_b_bound
