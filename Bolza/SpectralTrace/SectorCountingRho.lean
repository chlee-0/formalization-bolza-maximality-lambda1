/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SectorCountingBase
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Bolza.SpectralTrace.SectorCountingRho

open SectorCountingBase

theorem rho_rational_gap : (379 / 288 : ℝ) < (151 / 160) ^ 4 + (683 / 800) ^ 4 := by
  norm_num

/-- Two distinct slots yield two contributions even when their eigenvalues coincide. -/
theorem rho_other_slot_gt_ten {h : ℂ → ℝ} {ρ : ℕ → WithTop ℝ} {Tρ : ℝ}
    (hreal : ∀ x : ℝ, 0 ≤ h (x : ℂ))
    (himag : ∀ x : ℝ, 0 ≤ h ((x : ℂ) * Complex.I))
    (hfour : ∀ e : ℝ, e ≤ 4 → (151 / 160 : ℝ) ^ 4 ≤ h (spectralParameter e))
    (hten : ∀ e : ℝ, e ≤ 10 → (683 / 800 : ℝ) ^ 4 ≤ h (spectralParameter e))
    (htrace : HasSum (fun i => slotWeight h (ρ i)) Tρ)
    (hbound : Tρ < 379 / 288) {i j : ℕ} (hij : i ≠ j)
    (hi : ρ i ≤ ((4 : ℝ) : WithTop ℝ)) : ((10 : ℝ) : WithTop ℝ) < ρ j := by
  apply lt_of_not_ge
  intro hj
  have h₁ : (151 / 160 : ℝ) ^ 4 ≤ slotWeight h (ρ i) := le_slotWeight_of_le (h := h) hfour hi
  have h₂ : (683 / 800 : ℝ) ^ 4 ≤ slotWeight h (ρ j) := le_slotWeight_of_le (h := h) hten hj
  have htotal : slotWeight h (ρ i) + slotWeight h (ρ j) ≤ Tρ := by
    simpa only [Finset.sum_pair hij] using
      sum_slotWeight_le (h := h) (spectrum := ρ) hreal himag htrace {i, j}
  exact (not_lt_of_ge ((add_le_add h₁ h₂).trans htotal)) (hbound.trans rho_rational_gap)

end Bolza.SpectralTrace.SectorCountingRho
