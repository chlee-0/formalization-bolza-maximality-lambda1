/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith

noncomputable section

namespace Bolza.KYBall.EigenMaximumParity

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Taking the positive part preserves square integrability. -/
theorem memLp_pos_part {v : X → ℝ} (hv : MemLp v 2 μ) :
    MemLp (fun p => max (v p) 0) 2 μ := by
  have hm : AEStronglyMeasurable (fun p => max (v p) 0) μ :=
    (hv.aemeasurable.max aemeasurable_const).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).mpr
  apply Integrable.mono' hv.integrable_sq (hm.pow 2)
  filter_upwards with p
  change ‖(max (v p) 0)^2‖ ≤ v p ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (max (v p) 0))]
  by_cases hp : 0 ≤ v p
  · rw [max_eq_left hp]
  · rw [max_eq_right (le_of_not_ge hp)]
    simpa using sq_nonneg (v p)

/-- Odd parity under a measure-preserving map divides the unit mass equally. -/
theorem positive_mass_eq_half {v : X → ℝ} {σ : X → X}
    (hv : MemLp v 2 μ) (hσ : MeasurePreserving σ μ μ)
    (hodd : (fun p => v (σ p)) =ᵐ[μ] (fun p => -v p))
    (hunit : (∫ p, v p ^ 2 ∂μ) = 1) :
    (∫ p, (max (v p) 0)^2 ∂μ) = 1 / 2 := by
  let vp := fun p => (max (v p) 0)^2
  let vn := fun p => (max (-v p) 0)^2
  have hp : Integrable vp μ := (memLp_pos_part hv).integrable_sq
  have hn : Integrable vn μ := (memLp_pos_part hv.neg).integrable_sq
  have hm : AEStronglyMeasurable vp (Measure.map σ μ) := by
    rw [hσ.map_eq]
    exact hp.aestronglyMeasurable
  have hcomp := integral_map hσ.measurable.aemeasurable hm
  rw [hσ.map_eq] at hcomp
  have heq : (∫ p, vp p ∂μ) = ∫ p, vn p ∂μ := by
    calc
      _ = ∫ p, vp (σ p) ∂μ := hcomp
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hodd] with p hp
        simp only [vp, vn, hp]
  have htotal : (∫ p, vp p ∂μ) + (∫ p, vn p ∂μ) = 1 := by
    rw [← integral_add hp hn, ← hunit]
    apply integral_congr_ae
    filter_upwards with p
    by_cases hp : 0 ≤ v p
    · simp [vp, vn, max_eq_left hp, max_eq_right (neg_nonpos.mpr hp)]
    · have hn : v p ≤ 0 := le_of_not_ge hp
      simp [vp, vn, max_eq_right hn, max_eq_left (neg_nonneg.mpr hn), neg_sq]
  change (∫ p, vp p ∂μ) = 1 / 2
  linarith

end Bolza.KYBall.EigenMaximumParity
