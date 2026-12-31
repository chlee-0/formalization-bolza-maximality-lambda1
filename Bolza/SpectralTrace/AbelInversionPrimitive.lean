/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.AbelInversionBasic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Calculus.IteratedDeriv.Within

/-! Recovering a right-supported function from the integral of its derivative. -/

noncomputable section

open MeasureTheory Set
open Bolza.SpectralTrace.AbelInversionBasic (phi abel_eq_zero_of_le)

namespace Bolza.SpectralTrace.AbelInversionPrimitive

/-- The value at the upper endpoint in the fundamental theorem of calculus is zero. -/
theorem integral_derivWithin_eq_neg {Q : ℝ → ℝ} {M u : ℝ}
    (hQ : ContDiffOn ℝ 1 Q (Ici 0)) (hQM : ∀ w, M < w → Q w = 0) (hu : 0 ≤ u) :
    (∫ w in Ioi u, derivWithin Q (Ici 0) w) = -Q u := by
  let b := max M u + 1
  have hub : u ≤ b := by
    dsimp [b]
    linarith [le_max_right M u]
  have hMb : M < b := by
    dsimp [b]
    linarith [le_max_left M u]
  have hsub : Icc u b ⊆ Ici (0 : ℝ) := fun _ hw => hu.trans hw.1
  have hderiv : ∀ w ∈ Ioo u b, HasDerivAt Q (derivWithin Q (Ici 0) w) w := by
    intro w hw
    have hw0 := hu.trans_lt hw.1
    exact ((hQ.differentiableOn (by simp) w (mem_Ici.2 hw0.le)).hasDerivWithinAt).hasDerivAt
      (Ici_mem_nhds hw0)
  have hcontinuous := hQ.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  calc
    (∫ w in Ioi u, derivWithin Q (Ici 0) w) = ∫ w in u..b, derivWithin Q (Ici 0) w := by
      rw [intervalIntegral.integral_of_le hub]
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        Ioc_subset_Ioi_self fun w hw => ?_
      have hbw : b < w := lt_of_not_ge fun h => hw.2 ⟨hw.1, h⟩
      exact TauCeti.derivWithin_eq_zero_of_lt hQM (Ici 0) (hMb.trans hbw)
    _ = Q b - Q u := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hub
      (hQ.continuousOn.mono hsub) hderiv ((hcontinuous.mono hsub).intervalIntegrable_of_Icc hub)
    _ = -Q u := by rw [hQM b hMb, zero_sub]

/-- Inversion preserves the right support bound, including its endpoint. -/
theorem phi_eq_zero_of_le {Q : ℝ → ℝ} {M u : ℝ}
    (hQM : ∀ w, M < w → Q w = 0) (hu : M ≤ u) : phi Q u = 0 := by
  rw [phi, abel_eq_zero_of_le (fun _ hw => TauCeti.derivWithin_eq_zero_of_lt hQM (Ici 0) hw) hu,
    neg_zero, zero_div]

end Bolza.SpectralTrace.AbelInversionPrimitive
