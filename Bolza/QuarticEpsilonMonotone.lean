/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.QuarticBudgetMonotone

/-! Monotonicity of the trial-to-true majorants `ε₂'`, `ε₃'`.

These are the region II majorants. With `k = S t`, `s = k²`, `b = -½ log(1-s)` and the
notation of the uniform quartic budget (`QuarticBudgetMonotone.Inputs`):

    ε₂'(t) = 2 Λ_+ η_p² (b + k⁴/2) / t²,
    ε₃'(t) = F(2S³, 0) + 4 Λ_+ η_p √(3 P_φ) (p/√(αβ) + S³ t/2)
             + 2√2 Λ_+ S d_ψ √(4π) g₀ + Λ_+ S² r_χ √(4π) / 2.

The argument: `b/t² = (S²/2) ∑ sⁿ/(n+1)` and `k⁴/(2t²) = S⁴t²/2` make `ε₂'` nonnegative and
nondecreasing; only the second term of `ε₃'` depends on t, and it is nonnegative and
nondecreasing because `p` is and `α, β` are positive and nonincreasing.

* `bdiv_eq`: `b/t² = S² · β(t)⁻¹` with `β = betaS (k²) = 2s/L(s)` (this replaces the power
  series; `betaS_anti` is the monotonicity of `s/L(s)`).
* `pm_eps2`, `pm_eps3`: both are nonnegative and nondecreasing on `(0, r]` under `Valid r`.
* `eps_endpoint`: the form of the `uniform_margin` premises: `MonotoneOn` on `(0, r]` and
  `0 ≤ ε₃'(r)`, plus `0 ≤ ε(t) ≤ ε(r)` for `0 < t ≤ r`.

Scalar facts only. The physical inputs, the endpoint values `ε₂'(0.2483) ≤ 1.474·10⁻⁵`,
`ε₃'(0.2483) ≤ 0.037743`, and that these formulas majorize the actual trial-to-true errors are
not treated here. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.QuarticBudgetMonotone
open Real Set

namespace Inputs
variable (I : Inputs)

/-- `b = -½ log(1 - s)` with `s = k² = (S t)²`. -/
def bLog (t : ℝ) : ℝ := logL (I.k t ^ 2) / 2

/-- The displayed majorant `ε₂'(t) = 2 Λ_+ η_p² (b + k⁴/2) / t²`. -/
def eps2 (t : ℝ) : ℝ := 2 * I.Lam * I.etap ^ 2 * (I.bLog t + I.k t ^ 4 / 2) / t ^ 2

/-- The displayed majorant `ε₃'(t)`. -/
def eps3 (t : ℝ) : ℝ :=
  I.F (2 * I.S ^ 3) 0 +
    4 * I.Lam * I.etap * √(3 * I.Pphi) * (I.p t / √(I.alpha t * I.beta t) + I.S ^ 3 * t / 2) +
    2 * √2 * I.Lam * I.S * I.dpsi * √(4 * π) * I.g0 +
    I.Lam * I.S ^ 2 * I.rchi * √(4 * π) / 2

end Inputs

namespace Inputs
variable (I : Inputs) {r : ℝ}

section Valid
variable {I} (hV : I.Valid r)
include hV

/-- `b/t² = S² · β(t)⁻¹` on `(0, r]`. -/
theorem bdiv_eq {t : ℝ} (ht : t ∈ Ioc 0 r) : I.bLog t / t ^ 2 = I.S ^ 2 * (I.beta t)⁻¹ := by
  have hk := k_mem hV ht
  have hs0 : 0 < I.k t ^ 2 := pow_pos hk.1 2
  have hs1 : I.k t ^ 2 < 1 := by nlinarith
  have hL := logL_pos hs0 hs1
  have ht0 : t ≠ 0 := ht.1.ne'
  have hS0 : I.S ≠ 0 := hV.1.ne'
  have hb : I.beta t = 2 * I.k t ^ 2 / logL (I.k t ^ 2) := betaS_eq hs0 hs1
  rw [hb]
  unfold bLog
  generalize logL (I.k t ^ 2) = L at hL ⊢
  have hL0 : L ≠ 0 := hL.ne'
  unfold k
  first
    | (field_simp; ring)
    | field_simp

theorem F3_nonneg : 0 ≤ I.F (2 * I.S ^ 3) 0 := by
  obtain ⟨hS, -, -, -, he1, -, -, -, -, hR, -, hZ, he, -⟩ := id hV
  have : 0 < 1 - I.e ^ 2 := by linarith
  simp only [F]; positivity

theorem pm_bdiv : PM r (fun t => I.bLog t / t ^ 2) :=
  pm_congr (pm_mul (pm_const (sq_nonneg I.S)) (pm_inv (pa_beta hV)))
    (fun t ht => (bdiv_eq hV ht).symm)

theorem pm_eps2 : PM r I.eps2 := by
  obtain ⟨-, -, -, -, -, hL, -⟩ := id hV
  have hc : 0 ≤ 2 * I.Lam * I.etap ^ 2 := by
    have := etap_nonneg hV
    positivity
  refine pm_congr (pm_mul (pm_const hc)
    (pm_add (pm_bdiv hV) (pm_mul (pm_const (by positivity : (0:ℝ) ≤ I.S ^ 4 / 2)) pm_tsq))) ?_
  intro t ht
  have ht0 : t ≠ 0 := ht.1.ne'
  simp only [eps2, k]
  first
    | (field_simp; ring)
    | field_simp

theorem pm_eps3 : PM r I.eps3 := by
  obtain ⟨hS, -, -, -, -, hL, -, -, -, -, hP, -, -, hg0, hrc, -, hdp, -⟩ := id hV
  have he := etap_nonneg hV
  have hc1 : 0 ≤ 4 * I.Lam * I.etap * √(3 * I.Pphi) := by positivity
  have hc2 : 0 ≤ 2 * √2 * I.Lam * I.S * I.dpsi * √(4 * π) * I.g0 := by positivity
  have hc3 : 0 ≤ I.Lam * I.S ^ 2 * I.rchi * √(4 * π) / 2 := by positivity
  have hmid : PM r (fun t => 4 * I.Lam * I.etap * √(3 * I.Pphi) *
      (I.p t / √(I.alpha t * I.beta t) + I.S ^ 3 * t / 2)) :=
    pm_mul (pm_const hc1) (pm_add (pm_div (pm_p hV) (pa_sqrt (pa_ab hV)))
      (pm_congr (pm_mul (pm_const (by positivity : (0:ℝ) ≤ I.S ^ 3 / 2)) pm_id)
        (fun t _ => by ring)))
  exact pm_add (pm_add (pm_add (pm_const (F3_nonneg hV)) hmid) (pm_const hc2)) (pm_const hc3)

/-- The premises of `uniform_margin` and the endpoint bounds for `ε₂'`, `ε₃'`. -/
theorem eps_endpoint :
    MonotoneOn I.eps2 (Ioc 0 r) ∧ MonotoneOn I.eps3 (Ioc 0 r) ∧ 0 ≤ I.eps3 r ∧
      ∀ t ∈ Ioc 0 r, (0 ≤ I.eps2 t ∧ I.eps2 t ≤ I.eps2 r) ∧
        (0 ≤ I.eps3 t ∧ I.eps3 t ≤ I.eps3 r) := by
  have hr : r ∈ Ioc 0 r := ⟨hV.2.1, le_rfl⟩
  refine ⟨(pm_eps2 hV).2, (pm_eps3 hV).2, (pm_eps3 hV).1 r hr, fun t ht => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · exact (pm_eps2 hV).1 t ht
  · exact (pm_eps2 hV).2 ht hr ht.2
  · exact (pm_eps3 hV).1 t ht
  · exact (pm_eps3 hV).2 ht hr ht.2

end Valid

/-- Satisfiability: the example inputs of `QuarticBudgetMonotone` at `r = 0.2483`. -/
theorem example_eps : MonotoneOn exampleInputs.eps2 (Ioc 0 (2483 / 10000)) ∧
    MonotoneOn exampleInputs.eps3 (Ioc 0 (2483 / 10000)) :=
  ⟨(pm_eps2 example_valid).2, (pm_eps3 example_valid).2⟩

end Inputs

end Bolza.QuarticBudgetMonotone

run_cmd do
  for n in [``Bolza.QuarticBudgetMonotone.Inputs.bdiv_eq,
      ``Bolza.QuarticBudgetMonotone.Inputs.F3_nonneg,
      ``Bolza.QuarticBudgetMonotone.Inputs.pm_bdiv,
      ``Bolza.QuarticBudgetMonotone.Inputs.pm_eps2,
      ``Bolza.QuarticBudgetMonotone.Inputs.pm_eps3,
      ``Bolza.QuarticBudgetMonotone.Inputs.eps_endpoint,
      ``Bolza.QuarticBudgetMonotone.Inputs.example_eps] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.QuarticBudgetMonotone.Inputs.bdiv_eq
#print axioms Bolza.QuarticBudgetMonotone.Inputs.F3_nonneg
#print axioms Bolza.QuarticBudgetMonotone.Inputs.pm_bdiv
#print axioms Bolza.QuarticBudgetMonotone.Inputs.pm_eps2
#print axioms Bolza.QuarticBudgetMonotone.Inputs.pm_eps3
#print axioms Bolza.QuarticBudgetMonotone.Inputs.eps_endpoint
#print axioms Bolza.QuarticBudgetMonotone.Inputs.example_eps
