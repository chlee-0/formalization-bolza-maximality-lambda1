/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace Bolza.KYBall.EigenMaximumJensen

open MeasureTheory Set

/-- Jensen's inequality for the square of the positive part of a circular mean. -/
theorem mul_sq_pos_part_average_le {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    (b - a) * (max ((∫ θ in a..b, f θ) / (b - a)) 0)^2 ≤
      ∫ θ in a..b, (max (f θ) 0)^2 := by
  set c := (∫ θ in a..b, f θ) / (b - a) with hc
  have hlen : 0 < b - a := sub_pos.mpr hab
  by_cases h : c ≤ 0
  · rw [max_eq_right h]
    have hnonneg := intervalIntegral.integral_nonneg (μ := volume) hab.le
      (f := fun θ => (max (f θ) 0)^2) (fun θ _ => sq_nonneg _)
    simpa using hnonneg
  · have hc0 : 0 ≤ c := (lt_of_not_ge h).le
    have heval : (∫ θ in a..b, f θ) = c * (b - a) :=
      (div_eq_iff hlen.ne').mp hc.symm
    have hlc : ContinuousOn (fun θ => (2 * c) * f θ - c^2) (Icc a b) :=
      (continuousOn_const.mul hf).sub continuousOn_const
    have hpos : ContinuousOn (fun θ => max (f θ) 0) (Icc a b) :=
      continuous_max.comp_continuousOn (hf.prodMk continuousOn_const)
    have hrc : ContinuousOn (fun θ => (max (f θ) 0)^2) (Icc a b) := hpos.pow 2
    have hi := intervalIntegral.integral_mono_on hab.le
      (hlc.intervalIntegrable_of_Icc (μ := volume) hab.le) (hrc.intervalIntegrable_of_Icc (μ := volume) hab.le)
      (fun θ _ => by
        have hmul := mul_le_mul_of_nonneg_left (le_max_left (f θ) (0 : ℝ))
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc0)
        nlinarith only [hmul, sq_nonneg (max (f θ) 0 - c)])
    have hfi : IntervalIntegrable (fun θ => (2 * c) * f θ) volume a b :=
      (hf.intervalIntegrable_of_Icc (μ := volume) hab.le).const_mul _
    have hci : IntervalIntegrable (fun _ : ℝ => c^2) volume a b :=
      continuous_const.intervalIntegrable (μ := volume) _ _
    rw [intervalIntegral.integral_sub hfi hci, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, heval] at hi
    rw [max_eq_left hc0]
    convert hi using 1 <;> ring

/-- Apply the interval inequality along the constant-speed circle. -/
theorem circleAverage_positive_jensen {F : ℂ → ℝ} {t s : ℝ} (ht : t ∈ Icc 0 s)
    (hF : ContinuousOn F (Metric.closedBall 0 s)) :
    (max (Real.circleAverage F 0 t) 0)^2 ≤
      Real.circleAverage (fun u => (max (F u) 0)^2) 0 t := by
  have hθ : ContinuousOn (fun θ => F (circleMap 0 t θ)) (Icc 0 (2 * Real.pi)) := by
    apply hF.comp (continuous_circleMap 0 t).continuousOn
    intro θ _
    simpa only [Metric.mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_nonneg ht.1]
      using ht.2
  have hpos := Real.two_pi_pos
  have h := mul_sq_pos_part_average_le hpos hθ
  simp only [Real.circleAverage_def, smul_eq_mul, ← div_eq_inv_mul]
  apply (le_div_iff₀ hpos).mpr
  simpa only [sub_zero, mul_comm] using h

end Bolza.KYBall.EigenMaximumJensen
