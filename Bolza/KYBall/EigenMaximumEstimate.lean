/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace Bolza.KYBall.EigenMaximumEstimate

open MeasureTheory Set

/-- The disk where the affine profile in `cosh r - 1` is nonnegative lies in the unit disk. -/
theorem exists_cutoff (hcosh : (3 / 2 : ℝ) < Real.cosh 1) :
    ∃ a ∈ Ioo (0 : ℝ) 1, Real.cosh a = 3 / 2 := by
  let a := Real.arcosh (3 / 2)
  have ha : 0 ≤ a := Real.arcosh_nonneg (by norm_num)
  have hca : Real.cosh a = 3 / 2 := Real.cosh_arcosh (by norm_num)
  have hap : 0 < a := by
    by_contra! h
    have hzero : a = 0 := le_antisymm h ha
    rw [hzero, Real.cosh_zero] at hca
    norm_num at hca
  have ha1 := (Real.cosh_strictMonoOn.lt_iff_lt ha (by norm_num : (1 : ℝ) ∈ Ici 0)).mp
    (hca.trans_lt hcosh)
  exact ⟨a, ⟨hap, ha1⟩, hca⟩

/-- At a maximum, use the disk area and the eigenvalue upper bound in the radial flux. -/
theorem deriv_bound_of_flux_le {e m r d : ℝ} (hr : 0 < r) (hm : 0 ≤ m) (he : e ≤ 4)
    (hflux : -(2 * Real.pi * Real.sinh r) * d ≤
      e * m * (2 * Real.pi * (Real.cosh r - 1))) :
    -2 * m * Real.sinh r ≤ d := by
  have harea : 0 ≤ 2 * Real.pi * (Real.cosh r - 1) :=
    mul_nonneg Real.two_pi_pos.le (sub_nonneg.mpr (Real.one_le_cosh r))
  have hem := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hm) harea
  have hdiff : 2 * Real.pi * Real.sinh r * (2 * m * Real.sinh r) -
      4 * m * (2 * Real.pi * (Real.cosh r - 1)) =
      4 * Real.pi * m * (Real.cosh r - 1)^2 := by
    calc
      _ = 4 * Real.pi * m * Real.sinh r ^ 2 -
          4 * m * (2 * Real.pi * (Real.cosh r - 1)) := by ring
      _ = _ := by rw [Real.sinh_sq]; ring
  have hcompare : 4 * m * (2 * Real.pi * (Real.cosh r - 1)) ≤
      2 * Real.pi * Real.sinh r * (2 * m * Real.sinh r) := by
    apply sub_nonneg.mp
    rw [hdiff]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hm) (sq_nonneg _)
  have hfactor : 0 < 2 * Real.pi * Real.sinh r :=
    mul_pos Real.two_pi_pos (Real.sinh_pos_iff.mpr hr)
  have h := hflux.trans (hem.trans hcompare)
  refine le_of_mul_le_mul_left ?_ hfactor
  calc
    _ = -(2 * Real.pi * Real.sinh r * (2 * m * Real.sinh r)) := by ring
    _ ≤ -(-(2 * Real.pi * Real.sinh r) * d) := neg_le_neg h
    _ = _ := by ring

/-- Integrate the derivative bound from the center to reach the affine profile. -/
theorem profile_le {m a : ℝ} {b : ℝ → ℝ} (ha : 0 ≤ a) (hb0 : b 0 = m)
    (hb : ContinuousOn b (Icc 0 a)) (hbd : DifferentiableOn ℝ b (Ioo 0 a))
    (hder : ∀ r ∈ Ioo 0 a, -2 * m * Real.sinh r ≤ deriv b r) :
    ∀ r ∈ Icc 0 a, m * (1 - 2 * (Real.cosh r - 1)) ≤ b r := by
  let g := fun r : ℝ => b r + 2 * m * (Real.cosh r - 1)
  have hc : Continuous (fun r : ℝ => 2 * m * (Real.cosh r - 1)) :=
    continuous_const.mul (Real.continuous_cosh.sub continuous_const)
  have hm : MonotoneOn g (Icc 0 a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 a) (hb.add hc.continuousOn)
    · rw [interior_Icc]
      refine hbd.add (fun r _ => ?_)
      have hr := ((Real.hasDerivAt_cosh r).sub_const 1).const_mul (2 * m)
      exact hr.differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have hbr := (hbd r hr).differentiableAt (isOpen_Ioo.mem_nhds hr)
      have hcr := ((Real.hasDerivAt_cosh r).sub_const 1).const_mul (2 * m)
      rw [(hbr.hasDerivAt.add hcr).deriv]
      linarith [hder r hr]
  intro r hr
  have h := hm (show (0 : ℝ) ∈ Icc 0 a from ⟨le_rfl, ha⟩) hr hr.1
  simp only [g, hb0, Real.cosh_zero, sub_self, mul_zero, add_zero] at h
  linarith

/-- The integral of the squared affine profile using `z = cosh r - 1`. -/
theorem positive_profile_mass {m a : ℝ} (ha : 0 ≤ a) (hca : Real.cosh a = 3 / 2) :
    (∫ r in 0..a, 2 * Real.pi * Real.sinh r * (m * (1 - 2 * (Real.cosh r - 1)))^2) =
      Real.pi * m^2 / 3 := by
  let P := fun r : ℝ => -(Real.pi * m^2 / 3) * (1 - 2 * (Real.cosh r - 1))^3
  have hd (r : ℝ) :
      HasDerivAt P (2 * Real.pi * Real.sinh r * (m * (1 - 2 * (Real.cosh r - 1)))^2) r := by
    have h := ((hasDerivAt_const r (1 : ℝ)).sub
      (((Real.hasDerivAt_cosh r).sub_const 1).const_mul 2)).pow 3
    convert h.const_mul (-(Real.pi * m^2 / 3)) using 1 <;>
      simp only [Pi.pow_apply, Pi.sub_apply] <;> ring
  have hc : Continuous (fun r : ℝ =>
      2 * Real.pi * Real.sinh r * (m * (1 - 2 * (Real.cosh r - 1)))^2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha
    ((fun r hr => (hd r).continuousAt.continuousWithinAt) : ContinuousOn P (Icc 0 a))
    (fun r _ => hd r) (hc.intervalIntegrable (μ := volume) _ _)]
  dsimp [P]
  rw [Real.cosh_zero, hca]
  ring

/-- The profile mass is a lower bound for the circular positive-part mass. -/
theorem maximum_sq_le_of_radial_mass {m a : ℝ} {b : ℝ → ℝ} (hm : 0 ≤ m)
    (ha : 0 ≤ a) (hca : Real.cosh a = 3 / 2) (hb0 : b 0 = m)
    (hb : ContinuousOn b (Icc 0 a)) (hbd : DifferentiableOn ℝ b (Ioo 0 a))
    (hder : ∀ r ∈ Ioo 0 a, -2 * m * Real.sinh r ≤ deriv b r)
    (hmass : (∫ r in 0..a, 2 * Real.pi * Real.sinh r * (max (b r) 0)^2) ≤ 1 / 2) :
    Real.pi * m^2 / 3 ≤ 1 / 2 := by
  have hc : Continuous (fun r : ℝ =>
      2 * Real.pi * Real.sinh r * (m * (1 - 2 * (Real.cosh r - 1)))^2) := by fun_prop
  have hw : ContinuousOn (fun r : ℝ => 2 * Real.pi * Real.sinh r) (Icc 0 a) := by
    exact (continuous_const.mul Real.continuous_sinh).continuousOn
  have hpos : ContinuousOn (fun r => max (b r) 0) (Icc 0 a) :=
    continuous_max.comp_continuousOn (hb.prodMk continuousOn_const)
  have hi := (hw.mul (hpos.pow 2)).intervalIntegrable_of_Icc (μ := volume) ha
  rw [← positive_profile_mass (m := m) ha hca]
  refine (intervalIntegral.integral_mono_on ha (hc.intervalIntegrable (μ := volume) _ _) hi ?_).trans hmass
  intro r hr
  have hcr : Real.cosh r ≤ Real.cosh a := Real.cosh_le_cosh.mpr (by
    simpa only [abs_of_nonneg hr.1, abs_of_nonneg ha] using hr.2)
  have hp : 0 ≤ m * (1 - 2 * (Real.cosh r - 1)) :=
    mul_nonneg hm (by linarith)
  have h := (profile_le ha hb0 hb hbd hder r hr).trans (le_max_left (b r) 0)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp h 2)
    (mul_nonneg Real.two_pi_pos.le (Real.sinh_nonneg_iff.mpr hr.1))

end Bolza.KYBall.EigenMaximumEstimate
