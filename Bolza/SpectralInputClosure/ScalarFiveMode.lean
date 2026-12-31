/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.AiFiniteTrace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.NormNum

/-!
# One scalar five-mode exclusion

The comparison assumes `e 3 ≤ 3.839` and derives `3.9 < e 4`.
The index zero represents the constant mode.

If `e 4 ≤ 3.9`, the bounds on the scalar multiplier give a lower
bound on the sum over indices zero through four. The lemma `margin`
shows that this lower bound exceeds `21.4`, contradicting the
assumed upper bound on that sum.

The real-row estimate integrates Bessel's inequality for five modes.
-/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralInputClosure.ScalarFiveMode

open MeasureTheory
open scoped BigOperators InnerProductSpace

/-- The exact numerical separation used by this single scalar test. -/
theorem margin : (21.4 : ℝ) < (4.155 : ℝ)^2 + 3 * (1.031 : ℝ)^2 + 1 := by
  norm_num

/-- This is the numerical core of `FiniteModes.scalar`, with its actual
minimal low-spectrum input exposed. `W` is the separate signed scalar test,
not the scale-3/10 vector test. -/
theorem scalar_of_third_bound {e : ℕ → ℝ} (W : ℝ → ℝ)
    (he : Monotone e) (hzero : e 0 = 0) (hthird : e 3 ≤ 3.839)
    (hwzero : (4.155 : ℝ)^2 ≤ W 0)
    (hwthree : ∀ x, 0 ≤ x → x ≤ 3.839 → (1.031 : ℝ)^2 ≤ W x)
    (hwfour : ∀ x, 0 ≤ x → x ≤ 3.9 → 1 ≤ W x)
    (hfive : e 4 ≤ 3.9 → (∑ j : Fin 5, W (e j.val)) ≤ 21.4) :
    3.9 < e 4 := by
  by_contra! hfour
  have hnonneg (j : ℕ) : 0 ≤ e j :=
    hzero.symm.trans_le (he (Nat.zero_le j))
  have hlow (j : ℕ) (hj : j ≤ 3) : (1.031 : ℝ)^2 ≤ W (e j) :=
    hwthree _ (hnonneg j) ((he hj).trans hthird)
  have hsum := hfive hfour
  have hsum' :
      W (e 0) + (W (e 1) + (W (e 2) + (W (e 3) + W (e 4)))) ≤ 21.4 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_two] at hsum
    exact hsum
  rw [hzero] at hsum'
  linarith only [hsum', hwzero, hlow 1 (by norm_num),
    hlow 2 (by norm_num), hlow 3 le_rfl,
    hwfour _ (hnonneg 4) hfour]

/-- Bessel integrated for five real scalar modes. The kernel row, mode action,
normalization and measure are actual supplied objects, not correctness tags. -/
theorem five_le_of_real_rows {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure X) (v : Fin 5 → H) (row : X → H)
    (weight : Fin 5 → ℝ) (density : Fin 5 → X → ℝ)
    (hv : Orthonormal ℝ v)
    (hint : ∀ j, Integrable (density j) μ)
    (hnorm : ∀ j, (∫ x, density j x ∂μ) = 1)
    (hact : ∀ᵐ x ∂μ, ∀ j,
      ‖inner ℝ (v j) (row x)‖^2 = weight j * density j x)
    (hrow : Integrable (fun x => ‖row x‖^2) μ)
    (hgeom : (∫ x, ‖row x‖^2 ∂μ) ≤ 21.4) :
    ∑ j, weight j ≤ 21.4 := by
  classical
  let g : Fin 5 → X → ℝ := fun j x => weight j * density j x
  have hg : ∀ j ∈ (Finset.univ : Finset (Fin 5)), Integrable (g j) μ :=
    fun j _ => (hint j).const_mul (weight j)
  have hle : ∀ᵐ x ∂μ, (∑ j, g j x) ≤ ‖row x‖^2 := by
    filter_upwards [hact] with x hx
    have heq : (∑ j, g j x) = ∑ j, ‖inner ℝ (v j) (row x)‖^2 :=
      Finset.sum_congr rfl (fun j _ => (hx j).symm)
    exact heq.trans_le (hv.sum_inner_products_le (s := Finset.univ) (row x))
  have h := (integral_mono_ae (integrable_finsetSum _ hg) hrow hle).trans hgeom
  rw [integral_finsetSum _ hg] at h
  simpa only [g, integral_const_mul, hnorm, mul_one] using h

/-- A usable scalar endpoint on a real native counted basis after the single
test's actual row action and integrated geometric cap have been supplied. -/
theorem fourth_gt_of_real_rows {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure X) (v : Fin 5 → H) (row : X → H)
    (density : Fin 5 → X → ℝ) (e : ℕ → ℝ) (W : ℝ → ℝ)
    (he : Monotone e) (hzero : e 0 = 0) (hthird : e 3 ≤ 3.839)
    (hwzero : (4.155 : ℝ)^2 ≤ W 0)
    (hwthree : ∀ x, 0 ≤ x → x ≤ 3.839 → (1.031 : ℝ)^2 ≤ W x)
    (hwfour : ∀ x, 0 ≤ x → x ≤ 3.9 → 1 ≤ W x)
    (hv : Orthonormal ℝ v)
    (hint : ∀ j, Integrable (density j) μ)
    (hnorm : ∀ j, (∫ x, density j x ∂μ) = 1)
    (hact : ∀ᵐ x ∂μ, ∀ j,
      ‖inner ℝ (v j) (row x)‖^2 = W (e j.val) * density j x)
    (hrow : Integrable (fun x => ‖row x‖^2) μ)
    (hgeom : (∫ x, ‖row x‖^2 ∂μ) ≤ 21.4) :
    3.9 < e 4 := by
  apply scalar_of_third_bound W he hzero hthird hwzero hwthree hwfour
  intro _
  exact five_le_of_real_rows μ v row (fun j => W (e j.val)) density
    hv hint hnorm hact hrow hgeom

end Bolza.SpectralInputClosure.ScalarFiveMode
