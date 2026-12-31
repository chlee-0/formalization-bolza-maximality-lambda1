/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite spectral energy estimates on the form domain and their Parseval limit. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.RotationGapEnergy

open scoped BigOperators InnerProductSpace

variable {H L : Type*} [AddCommGroup H] [Module ℝ H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]
variable (J : H →ₗ[ℝ] L) (D : H →ₗ[ℝ] H →ₗ[ℝ] ℝ)
  (b : HilbertBasis ℕ ℝ L) (lambda : ℕ → ℝ) (w : ℕ → H)

private theorem finite_energy (hsymm : ∀ v t, D v t = D t v)
    (hnonneg : ∀ v, 0 ≤ D v v)
    (hw : ∀ n, J (w n) = b n)
    (heq : ∀ n v, D (w n) v = lambda n * inner ℝ (b n) (J v))
    (u : H) (s : Finset ℕ) :
    ∑ n ∈ s, lambda n * (inner ℝ (b n) (J u)) ^ 2 ≤ D u u := by
  let c (n : ℕ) := inner ℝ (b n) (J u)
  let z : H := ∑ n ∈ s, c n • w n
  have hon := (orthonormal_iff_ite.mp b.orthonormal)
  have hcoeff (i : ℕ) (hi : i ∈ s) : inner ℝ (b i) (J z) = c i := by
    simp only [z, map_sum, map_smul, hw, inner_sum, real_inner_smul_right]
    rw [Finset.sum_eq_single i]
    · rw [hon i i, if_pos rfl, mul_one]
    · intro j _ hj
      rw [hon i j, if_neg (Ne.symm hj), mul_zero]
    · intro h
      exact (h hi).elim
  have hform (v : H) : D z v = ∑ n ∈ s, c n * (lambda n * inner ℝ (b n) (J v)) := by
    simp only [z, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, heq]
  have hzu : D z u = ∑ n ∈ s, lambda n * c n ^ 2 := by
    rw [hform]
    apply Finset.sum_congr rfl
    intro n _
    change c n * (lambda n * c n) = _
    ring
  have hzz : D z z = ∑ n ∈ s, lambda n * c n ^ 2 := by
    rw [hform]
    apply Finset.sum_congr rfl
    intro n hn
    rw [hcoeff n hn]
    ring
  have h := hnonneg (u - z)
  simp only [map_sub, LinearMap.sub_apply] at h
  rw [hsymm u z, hzu, hzz] at h
  change (∑ n ∈ s, lambda n * c n ^ 2) ≤ D u u
  linarith only [h]

/-- If all coefficients below `q` vanish, finite form positivity and Parseval give
the energy bound for the original form-domain vector. -/
theorem lower_bound (hsymm : ∀ v t, D v t = D t v) (hnonneg : ∀ v, 0 ≤ D v v)
    (hw : ∀ n, J (w n) = b n)
    (heq : ∀ n v, D (w n) v = lambda n * inner ℝ (b n) (J v))
    (u : H) (q : ℝ) (hq : 0 ≤ q)
    (hvanish : ∀ n, lambda n < q → inner ℝ (b n) (J u) = 0) :
    q * ‖J u‖ ^ 2 ≤ D u u := by
  let c (n : ℕ) := inner ℝ (b n) (J u)
  have hterm (n : ℕ) : inner ℝ (J u) (b n) * inner ℝ (b n) (J u) = c n ^ 2 := by
    change inner ℝ (J u) (b n) * inner ℝ (b n) (J u) = (inner ℝ (b n) (J u)) ^ 2
    rw [real_inner_comm (b n) (J u), pow_two]
  have hs : HasSum (fun n => c n ^ 2) (‖J u‖ ^ 2) := by
    simpa only [hterm, real_inner_self_eq_norm_sq]
      using b.hasSum_inner_mul_inner (J u) (J u)
  rw [← (hs.mul_left q).tsum_eq]
  apply Real.tsum_le_of_sum_le (fun n => mul_nonneg hq (sq_nonneg (c n)))
  intro s
  refine (Finset.sum_le_sum (fun n _ => ?_)).trans
    (finite_energy J D b lambda w hsymm hnonneg hw heq u s)
  change q * c n ^ 2 ≤ lambda n * c n ^ 2
  obtain hn | hn := lt_or_ge (lambda n) q
  · have hc : c n = 0 := hvanish n hn
    simp [hc]
  · exact mul_le_mul_of_nonneg_right hn (sq_nonneg _)

end Bolza.SpectralTrace.RotationGapEnergy
