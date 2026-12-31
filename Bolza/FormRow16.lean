/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.FormNearKernelLoads
public import Bolza.QuarticBudgetMonotone

/-! Row 16 of the uniform quartic budget as a majorant of the near-kernel remainder.

`QuarticBudgetMonotone.Inputs.q I 15 t = 2Λ·p(t)·(T_χ(t)/t)/α(t)` with `p = T_ψ/t³`, so
`t⁴·q_16(t) = 2Λ·T_χ(t)·T_ψ(t)/α(t)`. With the load constants of the near-kernel remainder lemma
(`a = a_k`, `C = C_k`, `R = S t²`, `g = g_χ`, `n = n_χ`, coercivity constant `α`), the accepted
`FormNearKernelLoads.near_kernel_remainder` bound `T_χ·T_ψ/α` is exactly that row:

* `row16_source`: `2Λ · |⟪χ, 𝒜⁻¹ψ⟫ − (⟪χ,ψ⟫ − ℬ(ψ,χ))| ≤ t⁴ · q_16(t)`.

Form level. The surface facts (the actual a₀, ℬ and its `a_k`/`C_k` bound, coercivity, the load
of ψ, the bounds `g_χ`, `n_χ` on χ) and how this remainder enters the kernel trace are not in this file.
No numerical value, kernel inequality, family or radius follows. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.FormRow16
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Row 16 of the table bounds the near-kernel remainder. -/
theorem row16_source (I : QuarticBudgetMonotone.Inputs) (t : ℝ) (ht : 0 < t)
    (hα : 0 < I.alpha t) (hLam : 0 ≤ I.Lam) (hS : 0 ≤ I.S)
    (D0 N : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hD : ∀ u, 0 ≤ D0 u u) (hN : ∀ u, 0 ≤ N u u)
    (ha0 : ∀ u, ⟪u, u⟫_ℝ = D0 u u + 2 * N u u)
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hcoer : ∀ v, I.alpha t * ‖v‖ * ‖v‖ ≤ ⟪v, v⟫_ℝ + B v v)
    (hsym : ∀ v w, B v w = B w v) (hak : 0 ≤ I.ak t) (hCk : 0 ≤ I.Ck t)
    (hB : ∀ u v, |B u v| ≤ I.ak t * Real.sqrt (D0 u u) * Real.sqrt (D0 v v) +
      I.Ck t * Real.sqrt (N u u) * Real.sqrt (N v v))
    (χ ψ : V) (hload : ∀ v, |⟪ψ, v⟫_ℝ| ≤ (I.S * t ^ 2) * Real.sqrt (N v v))
    (hg : Real.sqrt (D0 χ χ) ≤ I.gchi t) (hn : Real.sqrt (N χ χ) ≤ I.nchi t) :
    2 * I.Lam * |⟪χ, (perturbedForm B (I.alpha t) hα hcoer).inverse ψ⟫_ℝ - (⟪χ, ψ⟫_ℝ - B ψ χ)| ≤
      t ^ 4 * QuarticBudgetMonotone.Inputs.q I 15 t := by
  have h := FormNearKernelLoads.near_kernel_remainder D0 N hD hN ha0 B (I.alpha t) hα hcoer hsym
    (I.ak t) (I.Ck t) hak hCk hB χ ψ (I.S * t ^ 2) (I.gchi t) (I.nchi t) (by positivity) hload hg hn
  have hT : (I.ak t * I.gchi t + I.Ck t * I.nchi t / Real.sqrt 2) *
      (I.ak t * (I.S * t ^ 2) / Real.sqrt 8 + I.Ck t * (I.S * t ^ 2) / (2 * Real.sqrt 2)) /
        I.alpha t = I.Tchi t * I.Tpsi t / I.alpha t := by
    simp only [QuarticBudgetMonotone.Inputs.Tchi, QuarticBudgetMonotone.Inputs.Tpsi]
    ring
  have hq : QuarticBudgetMonotone.Inputs.q I 15 t =
      2 * I.Lam * I.p t * (I.Tchi t / t) / I.alpha t := rfl
  have hrow : t ^ 4 * (2 * I.Lam * I.p t * (I.Tchi t / t) / I.alpha t) =
      2 * I.Lam * (I.Tchi t * I.Tpsi t / I.alpha t) := by
    simp only [QuarticBudgetMonotone.Inputs.p]
    field_simp [ht.ne', hα.ne']
    try ring
  rw [hq, hrow]
  exact mul_le_mul_of_nonneg_left (h.trans_eq hT) (by positivity)

end Bolza.FormRow16

#print axioms Bolza.FormRow16.row16_source
