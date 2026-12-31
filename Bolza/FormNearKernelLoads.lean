/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.Perturbation

/-! Explicit load bounds of the near-kernel remainder lemma (form level).

For the near-kernel remainder, `a₀(u,v) = D₀(u,v) + 2⟨u,v⟩`, `L₀ = Δ + 2`,
`𝒜 = a₀ + ℬ`, `ψ = L₀⁻¹ m`, `χ = L₀⁻¹ f`, `h = 𝒜⁻¹ m`, and

    ∫ f h = ∫ f ψ − ℬ(ψ,χ) + ℰ,   |ℰ| ≤ α⁻¹ ‖ℬχ‖_{a₀*} ‖ℬψ‖_{a₀*},
    ‖ℬψ‖_{a₀*} ≤ T_ψ = a_k S t²/√8 + C_k S t²/(2√2),   ‖ℬχ‖_{a₀*} ≤ T_χ = a_k g_χ + C_k n_χ/√2.

Setting here: a real Hilbert space V whose inner product IS `a₀`, given through two
nonnegative forms `D0` (energy) and `N` (the L² pairing) with `⟪u,u⟫ = D0 u u + 2 N u u`.
A load `ℓ(v) = ∫ r v` with `‖r‖₂ ≤ R` is represented by its `a₀`-Riesz vector ψ, so
`|⟪ψ, v⟫| ≤ R √(N v v)` for every v; ψ is then the weak solution `L₀⁻¹ r`.
`𝒜 = perturbedForm B c` (`Bolza.Perturbation`), with coercivity constant c = α.

- `sqrt_D_le`, `sqrt_N_le`: `√D0(v) ≤ ‖v‖`, `√N(v) ≤ ‖v‖/√2`.
- `weak_solution_bounds`: `√N(ψ) ≤ R/2` and `D0(ψ) ≤ R²/8` (the source's spectral bounds
  `‖L₀⁻¹r‖₂ ≤ ‖r‖₂/2`, `‖∇L₀⁻¹r‖₂ ≤ ‖r‖₂/√8`, proved here by testing with ψ itself).
- `dual_le`: if `|B u v| ≤ a √D0(u) √D0(v) + C √N(u) √N(v)`, then
  `‖B u‖ ≤ a √D0(u) + C √N(u)/√2` (the source's `a_k ‖∇u‖₂ + C_k ‖u‖₂/√2`).
- `T_psi`, `T_chi`: the two source bounds.
- `near_kernel_remainder`: the resolvent identity remainder is at most `T_χ T_ψ / c`.
- `inverse_mass_le`: if `β N(u) ≤ 𝒜(u,u)`, then `β N(𝒜⁻¹z) ≤ ‖z‖²/c`
  (the source's `β‖𝒜⁻¹F‖₂² ≤ ‖F‖²_{a₀*}/α`).
- `alpha_ge`: `(1-k)/(1+k) ≥ 54/71` for `0 ≤ k ≤ 0.136`.

Not here: the surface instance (that the actual `a₀`, ℬ, m, f satisfy these hypotheses with
`a = a_k`, `C = C_k`, `‖m‖₂ ≤ S t²`), the coercivity of the actual 𝒜, and the table rows. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.FormNearKernelLoads
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable (D0 N : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)

section Norms
variable (hD : ∀ u, 0 ≤ D0 u u) (hN : ∀ u, 0 ≤ N u u)
  (ha0 : ∀ u, ⟪u, u⟫_ℝ = D0 u u + 2 * N u u)
include hD hN ha0

theorem sqrt_D_le (v : V) : Real.sqrt (D0 v v) ≤ ‖v‖ := by
  have h : D0 v v ≤ ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ha0]; linarith [hN v]
  calc Real.sqrt (D0 v v) ≤ Real.sqrt (‖v‖ ^ 2) := Real.sqrt_le_sqrt h
    _ = ‖v‖ := Real.sqrt_sq (norm_nonneg v)

theorem sqrt_N_le (v : V) : Real.sqrt (N v v) ≤ ‖v‖ / Real.sqrt 2 := by
  have h : N v v ≤ ‖v‖ ^ 2 / 2 := by
    rw [← real_inner_self_eq_norm_sq, ha0]; linarith [hD v]
  calc Real.sqrt (N v v) ≤ Real.sqrt (‖v‖ ^ 2 / 2) := Real.sqrt_le_sqrt h
    _ = ‖v‖ / Real.sqrt 2 := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg v)]

/-- Testing the weak equation with the solution itself. -/
theorem weak_solution_bounds (ψ : V) (R : ℝ) (hR : 0 ≤ R)
    (hload : ∀ v, |⟪ψ, v⟫_ℝ| ≤ R * Real.sqrt (N v v)) :
    Real.sqrt (N ψ ψ) ≤ R / 2 ∧ D0 ψ ψ ≤ R ^ 2 / 8 := by
  have h1 : ⟪ψ, ψ⟫_ℝ ≤ R * Real.sqrt (N ψ ψ) := (le_abs_self _).trans (hload ψ)
  rw [ha0] at h1
  have hx0 : 0 ≤ Real.sqrt (N ψ ψ) := Real.sqrt_nonneg _
  have hxx : Real.sqrt (N ψ ψ) ^ 2 = N ψ ψ := Real.sq_sqrt (hN ψ)
  have key : D0 ψ ψ + 2 * Real.sqrt (N ψ ψ) ^ 2 ≤ R * Real.sqrt (N ψ ψ) := by
    rw [hxx]; exact h1
  have hDψ := hD ψ
  refine ⟨?_, ?_⟩
  · by_contra hc
    push_neg at hc
    have hpos : 0 < Real.sqrt (N ψ ψ) := by linarith
    have hm : 0 < Real.sqrt (N ψ ψ) * (2 * Real.sqrt (N ψ ψ) - R) :=
      mul_pos hpos (by linarith)
    nlinarith
  · nlinarith [sq_nonneg (Real.sqrt (N ψ ψ) - R / 4)]

/-- Dual norm of a perturbation dominated by the energy and mass parts of `a₀`. -/
theorem dual_le (B : V →L[ℝ] V →L[ℝ] ℝ) (a C : ℝ) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hB : ∀ u v, |B u v| ≤ a * Real.sqrt (D0 u u) * Real.sqrt (D0 v v) +
      C * Real.sqrt (N u u) * Real.sqrt (N v v)) (u : V) :
    ‖B u‖ ≤ a * Real.sqrt (D0 u u) + C * Real.sqrt (N u u) / Real.sqrt 2 := by
  have hM : 0 ≤ a * Real.sqrt (D0 u u) + C * Real.sqrt (N u u) / Real.sqrt 2 :=
    add_nonneg (mul_nonneg ha (Real.sqrt_nonneg _))
      (div_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro v
  rw [Real.norm_eq_abs]
  calc |B u v| ≤ a * Real.sqrt (D0 u u) * Real.sqrt (D0 v v) +
        C * Real.sqrt (N u u) * Real.sqrt (N v v) := hB u v
    _ ≤ a * Real.sqrt (D0 u u) * ‖v‖ + C * Real.sqrt (N u u) * (‖v‖ / Real.sqrt 2) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (sqrt_D_le D0 N hD hN ha0 v)
            (mul_nonneg ha (Real.sqrt_nonneg _)))
          (mul_le_mul_of_nonneg_left (sqrt_N_le D0 N hD hN ha0 v)
            (mul_nonneg hC (Real.sqrt_nonneg _)))
    _ = (a * Real.sqrt (D0 u u) + C * Real.sqrt (N u u) / Real.sqrt 2) * ‖v‖ := by ring

/-- The source bound `T_ψ` for the weak solution of a load of L² size at most R. -/
theorem T_psi (B : V →L[ℝ] V →L[ℝ] ℝ) (a C : ℝ) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hB : ∀ u v, |B u v| ≤ a * Real.sqrt (D0 u u) * Real.sqrt (D0 v v) +
      C * Real.sqrt (N u u) * Real.sqrt (N v v))
    (ψ : V) (R : ℝ) (hR : 0 ≤ R) (hload : ∀ v, |⟪ψ, v⟫_ℝ| ≤ R * Real.sqrt (N v v)) :
    ‖B ψ‖ ≤ a * R / Real.sqrt 8 + C * R / (2 * Real.sqrt 2) := by
  obtain ⟨hNψ, hDψ⟩ := weak_solution_bounds D0 N hD hN ha0 ψ R hR hload
  have hsD : Real.sqrt (D0 ψ ψ) ≤ R / Real.sqrt 8 := by
    calc Real.sqrt (D0 ψ ψ) ≤ Real.sqrt (R ^ 2 / 8) := Real.sqrt_le_sqrt hDψ
      _ = R / Real.sqrt 8 := by rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hR]
  have h := dual_le D0 N hD hN ha0 B a C ha hC hB ψ
  have h2 : a * Real.sqrt (D0 ψ ψ) ≤ a * (R / Real.sqrt 8) := mul_le_mul_of_nonneg_left hsD ha
  have h3 : C * Real.sqrt (N ψ ψ) / Real.sqrt 2 ≤ C * (R / 2) / Real.sqrt 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNψ hC) (Real.sqrt_nonneg _)
  have he : a * (R / Real.sqrt 8) + C * (R / 2) / Real.sqrt 2 =
      a * R / Real.sqrt 8 + C * R / (2 * Real.sqrt 2) := by ring
  linarith

/-- The source bound `T_χ` from energy and mass bounds of χ. -/
theorem T_chi (B : V →L[ℝ] V →L[ℝ] ℝ) (a C : ℝ) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hB : ∀ u v, |B u v| ≤ a * Real.sqrt (D0 u u) * Real.sqrt (D0 v v) +
      C * Real.sqrt (N u u) * Real.sqrt (N v v))
    (χ : V) (g n : ℝ) (hg : Real.sqrt (D0 χ χ) ≤ g) (hn : Real.sqrt (N χ χ) ≤ n) :
    ‖B χ‖ ≤ a * g + C * n / Real.sqrt 2 := by
  have h := dual_le D0 N hD hN ha0 B a C ha hC hB χ
  have h2 : a * Real.sqrt (D0 χ χ) ≤ a * g := mul_le_mul_of_nonneg_left hg ha
  have h3 : C * Real.sqrt (N χ χ) / Real.sqrt 2 ≤ C * n / Real.sqrt 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn hC) (Real.sqrt_nonneg _)
  linarith

/-- Near-kernel remainder lemma: the remainder of the resolvent identity is at most
`T_χ T_ψ / c` for `𝒜 = a₀ + B` with coercivity constant c. -/
theorem near_kernel_remainder (B : V →L[ℝ] V →L[ℝ] ℝ) (c : ℝ) (hc : 0 < c)
    (hcoer : ∀ v, c * ‖v‖ * ‖v‖ ≤ ⟪v, v⟫_ℝ + B v v) (hsym : ∀ v w, B v w = B w v)
    (a C : ℝ) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hB : ∀ u v, |B u v| ≤ a * Real.sqrt (D0 u u) * Real.sqrt (D0 v v) +
      C * Real.sqrt (N u u) * Real.sqrt (N v v))
    (χ ψ : V) (R g n : ℝ) (hR : 0 ≤ R) (hload : ∀ v, |⟪ψ, v⟫_ℝ| ≤ R * Real.sqrt (N v v))
    (hg : Real.sqrt (D0 χ χ) ≤ g) (hn : Real.sqrt (N χ χ) ≤ n) :
    |⟪χ, (perturbedForm B c hc hcoer).inverse ψ⟫_ℝ - (⟪χ, ψ⟫_ℝ - B ψ χ)| ≤
      (a * g + C * n / Real.sqrt 2) *
        (a * R / Real.sqrt 8 + C * R / (2 * Real.sqrt 2)) / c := by
  have hχ := T_chi D0 N hD hN ha0 B a C ha hC hB χ g n hg hn
  have hψ := T_psi D0 N hD hN ha0 B a C ha hC hB ψ R hR hload
  apply (pairing_error_dual_le B c hc hcoer hsym χ ψ).trans
  apply div_le_div_of_nonneg_right _ hc.le
  exact mul_le_mul hχ hψ (norm_nonneg _) ((norm_nonneg _).trans hχ)

end Norms

/-- `β N(𝒜⁻¹ z) ≤ ‖z‖²/c` when `β N ≤ 𝒜` on the diagonal. -/
theorem inverse_mass_le (B : V →L[ℝ] V →L[ℝ] ℝ) (c : ℝ) (hc : 0 < c)
    (hcoer : ∀ v, c * ‖v‖ * ‖v‖ ≤ ⟪v, v⟫_ℝ + B v v) (β : ℝ)
    (hF : ∀ u, β * N u u ≤ ⟪u, u⟫_ℝ + B u u) (z : V) :
    β * N ((perturbedForm B c hc hcoer).inverse z) ((perturbedForm B c hc hcoer).inverse z) ≤
      ‖z‖ ^ 2 / c := by
  have e := (perturbedForm B c hc hcoer).operator_inner ((perturbedForm B c hc hcoer).inverse z)
    ((perturbedForm B c hc hcoer).inverse z)
  rw [CoerciveForm.operator_inverse] at e
  have hh : ‖(perturbedForm B c hc hcoer).inverse z‖ ≤ ‖z‖ / c :=
    (perturbedForm B c hc hcoer).norm_inverse_apply_le z
  have hFh := hF ((perturbedForm B c hc hcoer).inverse z)
  generalize (perturbedForm B c hc hcoer).inverse z = h at e hh hFh ⊢
  have hform : ⟪h, h⟫_ℝ + B h h = ⟪z, h⟫_ℝ := by
    rw [e]
    simp [perturbedForm]
  have hzh : ⟪z, h⟫_ℝ ≤ ‖z‖ * (‖z‖ / c) :=
    (real_inner_le_norm z h).trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _))
  have he : ‖z‖ * (‖z‖ / c) = ‖z‖ ^ 2 / c := by ring
  linarith

/-- On the source ball `0 ≤ k ≤ 0.136`, `(1-k)/(1+k) ≥ 54/71`. -/
theorem alpha_ge (k : ℝ) (hk : 0 ≤ k) (hk1 : k ≤ 136 / 1000) :
    (54 : ℝ) / 71 ≤ (1 - k) / (1 + k) := by
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  linarith

end Bolza.FormNearKernelLoads

run_cmd do
  for n in [``Bolza.FormNearKernelLoads.sqrt_D_le, ``Bolza.FormNearKernelLoads.sqrt_N_le,
      ``Bolza.FormNearKernelLoads.weak_solution_bounds, ``Bolza.FormNearKernelLoads.dual_le,
      ``Bolza.FormNearKernelLoads.T_psi, ``Bolza.FormNearKernelLoads.T_chi,
      ``Bolza.FormNearKernelLoads.near_kernel_remainder,
      ``Bolza.FormNearKernelLoads.inverse_mass_le, ``Bolza.FormNearKernelLoads.alpha_ge] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.FormNearKernelLoads.sqrt_D_le
#print axioms Bolza.FormNearKernelLoads.sqrt_N_le
#print axioms Bolza.FormNearKernelLoads.weak_solution_bounds
#print axioms Bolza.FormNearKernelLoads.dual_le
#print axioms Bolza.FormNearKernelLoads.T_psi
#print axioms Bolza.FormNearKernelLoads.T_chi
#print axioms Bolza.FormNearKernelLoads.near_kernel_remainder
#print axioms Bolza.FormNearKernelLoads.inverse_mass_le
#print axioms Bolza.FormNearKernelLoads.alpha_ge
