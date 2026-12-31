/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.QuarticEpsilonMonotone

/-! The term `2λ Q₁(ψ, χ_W)` of `TraceRBound.trace_r_bound` against the frozen term.

Source: the Region II proof. With
`R = (Δ+2)⁻¹`, `ψ = R m`, `χ_W = R Ŵ`, frozen fields `ψ̃`, `χ̃` and residuals
`r_ψ* = m − L₀ψ̃`, `r_W* = Ŵ − L₀χ̃`:

* `s23_identity` (bilinear, exact):
  `Q₁(ψ, χ_W) − Q₁(ψ̃, χ̃) = Q₁(ψ, χ_W − χ̃) + Q₁(ψ − ψ̃, χ̃)`.
* `s23_realize`: with `R` linear, `ψ = R m`, `χ_W = R Ŵ`, `R (L₀ψ̃) = ψ̃`, `R (L₀χ̃) = χ̃`:
  `χ_W − χ̃ = R r_W*` and `ψ − ψ̃ = R r_ψ*`.
* `eps3_split`: `ε₃'(t) = F(2S³,0) + e₃ + K_ψ + K_χ` (definitional), with the literal summands
  `K_ψ = 2√2 Λ S d_ψ √(4π) g₀` and `K_χ = Λ S² r_χ √(4π)/2`.
* `s23_bound`: `2λ Q₁(ψ, χ_W) ≤ 2λ Q₁(ψ̃, χ̃) + t³ (K_ψ + K_χ)` from
  `|Q₁(f,g)| ≤ 2St √B(f,f) √B(g,g)` (the `hQ1` form of `trace_r_bound`),
  `√B(Rv,Rv) ≤ ‖v‖₂/√8`, `√B(ψ,ψ) ≤ g_ψ t²` (the `hpsi` form), `√B(χ̃,χ̃) ≤ g₀`, and the
  residual L² bounds `‖r_W*‖₂ ≤ r_χ √(4π)`, `‖r_ψ*‖₂ ≤ 2 d_ψ t² √(4π)`.

The L² residual bounds are hypotheses. In the source they follow from the sup bounds
`‖r_W*‖∞ ≤ r_χ`, `‖r_ψ*‖∞ ≤ 2d_ψt²` and area `4π`; those, the physical fields, the weak-inverse
identities and the uniqueness of the frozen normalization `χ̃ = χ̃_{W,0}/μ` are not proved here.
The uniform version is stated; the sector refinement (A = 3B) is not treated.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.TraceS23
open Real QuarticBudgetMonotone

variable {Ev Ef : Type*} [AddCommGroup Ev] [Module ℝ Ev] [AddCommGroup Ef] [Module ℝ Ef]

/-- The exact S23 bilinear identity. -/
theorem s23_identity (Q1 : Ev →ₗ[ℝ] Ev →ₗ[ℝ] ℝ) (ψ χW ψt χt : Ev) :
    Q1 ψ χW - Q1 ψt χt = Q1 ψ (χW - χt) + Q1 (ψ - ψt) χt := by
  simp only [map_sub, LinearMap.sub_apply]
  ring

/-- The two differences are the weak inverse of the two residuals. -/
theorem s23_realize (R : Ef →ₗ[ℝ] Ev) (m What Lψ Lχ : Ef) (ψ χW ψt χt : Ev)
    (hψ : ψ = R m) (hχW : χW = R What) (hψt : R Lψ = ψt) (hχt : R Lχ = χt) :
    χW - χt = R (What - Lχ) ∧ ψ - ψt = R (m - Lψ) := by
  refine ⟨?_, ?_⟩
  · rw [hχW, ← hχt, map_sub]
  · rw [hψ, ← hψt, map_sub]

/-- `ε₃'` with its third and fourth summands named. -/
theorem eps3_split (I : Inputs) (t : ℝ) :
    I.eps3 t = I.F (2 * I.S ^ 3) 0 +
      4 * I.Lam * I.etap * √(3 * I.Pphi) * (I.p t / √(I.alpha t * I.beta t) + I.S ^ 3 * t / 2) +
      2 * √2 * I.Lam * I.S * I.dpsi * √(4 * π) * I.g0 +
      I.Lam * I.S ^ 2 * I.rchi * √(4 * π) / 2 := rfl

theorem sqrt_eight : √8 = 2 * √2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- S23 uniform bound: the physical term is the frozen term plus the last two `ε₃'` summands. -/
theorem s23_bound (I : Inputs) (t lam : ℝ) (ht : 0 ≤ t) (hS : 0 ≤ I.S) (hdpsi : 0 ≤ I.dpsi)
    (hrchi : 0 ≤ I.rchi) (hlam0 : 0 ≤ lam) (hlam : lam ≤ I.Lam)
    (B : Ev → Ev → ℝ) (Q1 : Ev →ₗ[ℝ] Ev →ₗ[ℝ] ℝ)
    (hQ1 : ∀ f g, |Q1 f g| ≤ 2 * (I.S * t) * (√(B f f) * √(B g g)))
    (R : Ef →ₗ[ℝ] Ev) (L2 : Ef → ℝ) (hR : ∀ v, √(B (R v) (R v)) ≤ L2 v / √8)
    (m What Lψ Lχ : Ef) (ψ χW ψt χt : Ev)
    (hψ : ψ = R m) (hχW : χW = R What) (hψt : R Lψ = ψt) (hχt : R Lχ = χt)
    (hpsi : √(B ψ ψ) ≤ I.gpsi * t ^ 2) (hg0 : √(B χt χt) ≤ I.g0)
    (hrW : L2 (What - Lχ) ≤ I.rchi * √(4 * π))
    (hrψ : L2 (m - Lψ) ≤ 2 * I.dpsi * t ^ 2 * √(4 * π)) :
    2 * lam * Q1 ψ χW ≤ 2 * lam * Q1 ψt χt +
      t ^ 3 * (2 * √2 * I.Lam * I.S * I.dpsi * √(4 * π) * I.g0 +
        I.Lam * I.S ^ 2 * I.rchi * √(4 * π) / 2) := by
  obtain ⟨hu, hv⟩ := s23_realize R m What Lψ Lχ ψ χW ψt χt hψ hχW hψt hχt
  have hid := s23_identity Q1 ψ χW ψt χt
  rw [hu, hv] at hid
  set u := R (What - Lχ)
  set v := R (m - Lψ)
  have h8 : 0 < √8 := by positivity
  have hpi : 0 ≤ √(4 * π) := Real.sqrt_nonneg _
  have hgψ0 : 0 ≤ I.gpsi * t ^ 2 := by unfold Inputs.gpsi; positivity
  have hBu : √(B u u) ≤ I.rchi * √(4 * π) / √8 :=
    (hR _).trans (div_le_div_of_nonneg_right hrW h8.le)
  have hBv : √(B v v) ≤ 2 * I.dpsi * t ^ 2 * √(4 * π) / √8 :=
    (hR _).trans (div_le_div_of_nonneg_right hrψ h8.le)
  have hSt : 0 ≤ 2 * (I.S * t) := by positivity
  have ha : |Q1 ψ u| ≤ 2 * (I.S * t) * ((I.gpsi * t ^ 2) * (I.rchi * √(4 * π) / √8)) :=
    (hQ1 ψ u).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hpsi hBu (Real.sqrt_nonneg _) hgψ0) hSt)
  have hb : |Q1 v χt| ≤ 2 * (I.S * t) * ((2 * I.dpsi * t ^ 2 * √(4 * π) / √8) * I.g0) :=
    (hQ1 v χt).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hBv hg0 (Real.sqrt_nonneg _) (by positivity)) hSt)
  have hA0 : 0 ≤ 2 * (I.S * t) * ((I.gpsi * t ^ 2) * (I.rchi * √(4 * π) / √8)) := by
    unfold Inputs.gpsi; positivity
  have hB0 : 0 ≤ 2 * (I.S * t) * ((2 * I.dpsi * t ^ 2 * √(4 * π) / √8) * I.g0) :=
    (abs_nonneg _).trans hb
  have hsum : Q1 ψ u + Q1 v χt ≤
      2 * (I.S * t) * ((I.gpsi * t ^ 2) * (I.rchi * √(4 * π) / √8)) +
        2 * (I.S * t) * ((2 * I.dpsi * t ^ 2 * √(4 * π) / √8) * I.g0) :=
    add_le_add ((le_abs_self _).trans ha) ((le_abs_self _).trans hb)
  have hval : 2 * I.Lam * (2 * (I.S * t) * ((I.gpsi * t ^ 2) * (I.rchi * √(4 * π) / √8)) +
        2 * (I.S * t) * ((2 * I.dpsi * t ^ 2 * √(4 * π) / √8) * I.g0)) =
      t ^ 3 * (2 * √2 * I.Lam * I.S * I.dpsi * √(4 * π) * I.g0 +
        I.Lam * I.S ^ 2 * I.rchi * √(4 * π) / 2) := by
    unfold Inputs.gpsi
    rw [sqrt_eight]
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hQ : Q1 ψ χW = Q1 ψt χt + (Q1 ψ u + Q1 v χt) := by linarith
  rw [hQ, mul_add, ← hval]
  have hle : 2 * lam * (Q1 ψ u + Q1 v χt) ≤ 2 * I.Lam * (2 * (I.S * t) * ((I.gpsi * t ^ 2) *
      (I.rchi * √(4 * π) / √8)) + 2 * (I.S * t) * ((2 * I.dpsi * t ^ 2 * √(4 * π) / √8) * I.g0)) :=
    calc 2 * lam * (Q1 ψ u + Q1 v χt)
        ≤ 2 * lam * (2 * (I.S * t) * ((I.gpsi * t ^ 2) * (I.rchi * √(4 * π) / √8)) +
          2 * (I.S * t) * ((2 * I.dpsi * t ^ 2 * √(4 * π) / √8) * I.g0)) :=
          mul_le_mul_of_nonneg_left hsum (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hA0 hB0)
  linarith

end Bolza.TraceS23

run_cmd do
  for n in [
    ``Bolza.TraceS23.s23_identity,
    ``Bolza.TraceS23.s23_realize,
    ``Bolza.TraceS23.eps3_split,
    ``Bolza.TraceS23.s23_bound] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.TraceS23.s23_identity
#print axioms Bolza.TraceS23.s23_realize
#print axioms Bolza.TraceS23.eps3_split
#print axioms Bolza.TraceS23.s23_bound
