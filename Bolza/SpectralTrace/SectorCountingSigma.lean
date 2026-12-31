/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SectorCountingBase
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Bolza.SpectralTrace.SectorCountingSigma

open SectorCountingBase

theorem sigma_rational_gap : (911 / 1152 : ℝ) < (151 / 160) ^ 4 := by
  norm_num

/-- A single low sign-twist slot exceeds the entire trace bound. -/
theorem sigma_slot_gt_four {h : ℂ → ℝ} {σ : ℕ → WithTop ℝ} {Tσ : ℝ}
    (hreal : ∀ x : ℝ, 0 ≤ h (x : ℂ))
    (himag : ∀ x : ℝ, 0 ≤ h ((x : ℂ) * Complex.I))
    (hfour : ∀ e : ℝ, e ≤ 4 → (151 / 160 : ℝ) ^ 4 ≤ h (spectralParameter e))
    (htrace : HasSum (fun i => slotWeight h (σ i)) Tσ)
    (hbound : Tσ < 911 / 1152) (i : ℕ) : ((4 : ℝ) : WithTop ℝ) < σ i := by
  apply lt_of_not_ge
  intro hi
  have hslot : (151 / 160 : ℝ) ^ 4 ≤ slotWeight h (σ i) :=
    le_slotWeight_of_le (h := h) hfour hi
  have htotal : slotWeight h (σ i) ≤ Tσ := by
    simpa only [Finset.sum_singleton] using
      sum_slotWeight_le (h := h) (spectrum := σ) hreal himag htrace {i}
  exact (not_lt_of_ge (hslot.trans htotal)) (hbound.trans sigma_rational_gap)

end Bolza.SpectralTrace.SectorCountingSigma
