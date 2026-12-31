/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace Bolza.KYBall.EigenMaximumFrame

open scoped BigOperators

/-- Euclidean unit coefficients give a unit vector of an orthonormal frame. -/
theorem unit_combination {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {φ : Fin 3 → V} (hφ : Orthonormal ℝ φ) {c : Fin 3 → ℝ}
    (hc : ∑ i, c i ^ 2 = 1) : ‖∑ i, c i • φ i‖ = 1 := by
  have h := hφ.inner_sum c c Finset.univ
  simp only [real_inner_self_eq_norm_sq, RCLike.conj_to_real, ← sq, hc] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using h)

/-- Optimize the pointwise bound over the real unit coefficient sphere. -/
theorem sum_sq_le {a : Fin 3 → ℝ}
    (h : ∀ c : Fin 3 → ℝ, (∑ i, c i ^ 2) = 1 →
      Real.pi * (∑ i, c i * a i)^2 / 3 ≤ 1 / 2) :
    (∑ i, a i ^ 2) ≤ 3 / (2 * Real.pi) ∧ (∑ i, a i ^ 2) < 1 / 2 := by
  let A := ∑ i, a i ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ => sq_nonneg (a i))
  have hπ := Real.two_pi_pos
  have hstrict : 3 / (2 * Real.pi) < (1 : ℝ) / 2 :=
    (div_lt_iff₀ hπ).mpr (by linarith [Real.pi_gt_three])
  suffices hle : A ≤ 3 / (2 * Real.pi) from ⟨hle, hle.trans_lt hstrict⟩
  rcases hA.eq_or_lt with hzero | hpos
  · rw [← hzero]
    exact div_nonneg (by norm_num) hπ.le
  let s := Real.sqrt A
  have hs : 0 < s := Real.sqrt_pos.mpr hpos
  have hs2 : s^2 = A := Real.sq_sqrt hA
  let c := fun i => a i / s
  have hc : ∑ i, c i ^ 2 = 1 := by
    simp only [c, div_pow, ← Finset.sum_div]
    change A / s^2 = 1
    rw [hs2, div_self hpos.ne']
  have hca : ∑ i, c i * a i = s := by
    calc
      _ = ∑ i, a i ^ 2 / s := Finset.sum_congr rfl (fun i _ => by
        dsimp only [c]
        rw [div_mul_eq_mul_div, ← sq])
      _ = A / s := (Finset.sum_div _ _ _).symm
      _ = s := (div_eq_iff hs.ne').mpr (by rw [← hs2, sq])
  have hC := h c hc
  rw [hca, hs2] at hC
  apply (le_div_iff₀ hπ).mpr
  linarith

end Bolza.KYBall.EigenMaximumFrame
