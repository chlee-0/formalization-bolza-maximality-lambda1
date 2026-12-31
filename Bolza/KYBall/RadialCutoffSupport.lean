/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.WeakRadialCutoff

/-! Only the transition annulus contributes to the cutoff's radial derivative. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.RadialCutoffSupport

open Filter MeasureTheory Set
open scoped Topology
open WeakRadialCutoff

theorem deriv_zero_before {r ε s : ℝ} (hε : 0 < ε) (hs : s < r) :
    deriv (cutoff r ε) s = 0 := by
  have he : cutoff r ε =ᶠ[𝓝 s] (fun _ => (1 : ℝ)) := by
    filter_upwards [eventually_lt_nhds hs] with t ht
    exact cutoff_of_le hε ht.le
  simpa only [deriv_const] using he.deriv_eq

theorem deriv_zero_after {r ε s : ℝ} (hε : 0 < ε) (hs : r + ε < s) :
    deriv (cutoff r ε) s = 0 := by
  have he : cutoff r ε =ᶠ[𝓝 s] (fun _ => (0 : ℝ)) := by
    filter_upwards [eventually_gt_nhds hs] with t ht
    exact cutoff_of_add_le hε ht.le
  simpa only [deriv_const] using he.deriv_eq

/-- Polar integration up to a radius beyond the transition annulus can be restricted to the
cutoff's transition annulus. The radius endpoints have zero measure. -/
theorem integral_to_radius_eq_annulus (F : ℝ → ℝ) (hF : Continuous F) {r ε R : ℝ}
    (hr : 0 ≤ r) (hε : 0 < ε) (hend : r + ε ≤ R) :
    (∫ s in (0 : ℝ)..R, F s * deriv (cutoff r ε) s) =
      ∫ s in r..r + ε, F s * deriv (cutoff r ε) s := by
  let P := fun s => F s * deriv (cutoff r ε) s
  have hP : Continuous P := hF.mul (cutoff_contDiff r ε (n := 1)).continuous_deriv_one
  have hbefore : (∫ s in (0 : ℝ)..r, P s) = 0 := by
    rw [intervalIntegral.integral_of_le hr, integral_Ioc_eq_integral_Ioo]
    calc
      _ = ∫ _ in Ioo (0 : ℝ) r, (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro s hs
        simp only [P, deriv_zero_before hε hs.2, mul_zero]
      _ = 0 := by simp
  have hafter : (∫ s in r + ε..R, P s) = 0 := by
    rw [intervalIntegral.integral_of_le hend, integral_Ioc_eq_integral_Ioo]
    calc
      _ = ∫ _ in Ioo (r + ε) R, (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro s hs
        simp only [P, deriv_zero_after hε hs.1, mul_zero]
      _ = 0 := by simp
  change (∫ s in (0 : ℝ)..R, P s) = ∫ s in r..r + ε, P s
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hP.intervalIntegrable (μ := volume) 0 (r + ε)) (hP.intervalIntegrable (r + ε) R),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hP.intervalIntegrable (μ := volume) 0 r) (hP.intervalIntegrable r (r + ε)),
    hbefore, hafter, zero_add, add_zero]

/-- Restrict polar integration over the unit disk to the transition annulus. -/
theorem integral_eq_annulus (F : ℝ → ℝ) (hF : Continuous F) {r ε : ℝ}
    (hr : 0 ≤ r) (hε : 0 < ε) (hend : r + ε ≤ 1) :
    (∫ s in (0 : ℝ)..1, F s * deriv (cutoff r ε) s) =
      ∫ s in r..r + ε, F s * deriv (cutoff r ε) s :=
  integral_to_radius_eq_annulus F hF hr hε hend

end Bolza.KYBall.RadialCutoffSupport

#print axioms Bolza.KYBall.RadialCutoffSupport.integral_eq_annulus
#print axioms Bolza.KYBall.RadialCutoffSupport.integral_to_radius_eq_annulus
