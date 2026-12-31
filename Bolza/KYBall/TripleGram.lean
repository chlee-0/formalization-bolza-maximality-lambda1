/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
set_option autoImplicit false

open scoped BigOperators

namespace Bolza.KYBall.TripleGram

section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The zero sum fixes the common off-diagonal entry
once permutation invariance has identified the two classes of entries. -/
theorem gram_entries (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Z : Fin 3 → V)
    (hZ : ∑ i, Z i = 0)
    (hperm : ∀ (σ : Equiv.Perm (Fin 3)) i j, b (Z (σ i)) (Z (σ j)) = b (Z i) (Z j))
    (i j : Fin 3) :
    b (Z i) (Z j) = if i = j then b (Z 0) (Z 0) else -(b (Z 0) (Z 0)) / 2 := by
  have hdiag (k : Fin 3) : b (Z k) (Z k) = b (Z 0) (Z 0) := by
    simpa only [Equiv.swap_apply_left] using hperm (Equiv.swap 0 k) 0 0
  have hoff (a c : Fin 3) (hac : a ≠ c) : b (Z a) (Z c) = b (Z 0) (Z 1) := by
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 a
    have hσ0 : σ 0 = a := Equiv.swap_apply_left 0 a
    have hσ1 : a ≠ σ 1 := by
      intro h
      have h01 : (0 : Fin 3) ≠ 1 := by decide +kernel
      exact h01 (σ.injective (hσ0.trans h))
    let π : Equiv.Perm (Fin 3) := σ.trans (Equiv.swap (σ 1) c)
    have hπ0 : π 0 = a := by
      change Equiv.swap (σ 1) c (σ 0) = a
      rw [hσ0, Equiv.swap_apply_of_ne_of_ne hσ1 hac]
    have hπ1 : π 1 = c := Equiv.swap_apply_left (σ 1) c
    simpa only [hπ0, hπ1] using hperm π 0 1
  have hrow : ∑ k, b (Z 0) (Z k) = 0 := by
    rw [← map_sum, hZ, map_zero]
  have h02 : b (Z 0) (Z 2) = b (Z 0) (Z 1) := hoff 0 2 (by decide +kernel)
  rw [Fin.sum_univ_three, h02] at hrow
  have hoffValue : b (Z 0) (Z 1) = -(b (Z 0) (Z 0)) / 2 := by
    linarith only [hrow]
  by_cases hij : i = j
  · subst j
    rw [if_pos (rfl : i = i)]
    exact hdiag i
  · rw [if_neg hij, hoff i j hij, hoffValue]

/-- The weighted pairing of two columns for the real bilinear form `b`. -/
noncomputable def weightedPairing
    (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (W : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → V) : ℝ :=
  ∑ i, ∑ j, W i j * b (u i) (v j)

/-- The scalar `h = |x|² - xᵀ U x / 2`. -/
noncomputable def height (U : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (∑ i, x i ^ 2) - (∑ i, ∑ j, x i * U i j * x j) / 2

/-- The mass and energy contractions in the KY triple Gram identity for
`uᵢ = -xᵢ Zᵢ` and `W = I + U`. -/
theorem weighted_quadratic (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Z : Fin 3 → V)
    (hZ : ∑ i, Z i = 0)
    (hperm : ∀ (σ : Equiv.Perm (Fin 3)) i j, b (Z (σ i)) (Z (σ j)) = b (Z i) (Z j))
    (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : ∀ i, U i i = 0) (x : Fin 3 → ℝ) :
    weightedPairing b (1 + U) (fun i => (-x i) • Z i) (fun i => (-x i) • Z i) =
      b (Z 0) (Z 0) * height U x := by
  calc
    _ = ∑ i : Fin 3, ∑ j : Fin 3,
        ((if i = j then b (Z 0) (Z 0) * x i ^ 2 else 0) -
          b (Z 0) (Z 0) * (x i * U i j * x j) / 2) := by
      unfold weightedPairing
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Matrix.add_apply]
      by_cases hij : i = j
      · subst j
        simp only [Matrix.one_apply_eq, hU i, gram_entries b Z hZ hperm i i,
          if_pos (rfl : i = i), if_true] <;> ring
      · simp only [Matrix.one_apply_ne hij, gram_entries b Z hZ hperm i j, if_neg hij]
        ring
    _ = _ := by
      norm_num [height, Fin.sum_univ_three] <;> ring

end

end Bolza.KYBall.TripleGram
