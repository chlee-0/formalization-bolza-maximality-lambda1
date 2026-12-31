/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.LineExclusion

/-! Trace sum and elliptic kernel bound for the two-dimensional representation. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.PlaneTestMargins

open MeasureTheory Set LineExclusion
open scoped BigOperators

/-- Traces of the powers of the rotations of orders 8, 3, 2 in the two-dimensional representation. -/
def w2Trace : Fin 3 → ℕ → ℂ := ![fun n => if n % 2 = 0 then 2 else 0, fun _ => -1, fun _ => 0]

theorem w2_sum (J : ℝ → ℂ) :
    (∑ i : Fin 3, ∑ n ∈ Finset.Ico 1 (coneOrder i),
      w2Trace i n / (coneOrder i : ℂ) * J (Real.cos (2 * Real.pi * (n : ℝ) / (coneOrder i : ℝ)))) =
      1 / 2 * J 0 + 1 / 4 * J (-1) - 2 / 3 * J (-(1 / 2)) := by
  have c2 : Real.cos (2 * Real.pi * ((2 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) = 0 := by
    rw [← Real.cos_pi_div_two]; congr 1; push_cast; ring
  have c4 : Real.cos (2 * Real.pi * ((4 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) = -1 := by
    rw [← Real.cos_pi]; congr 1; push_cast; ring
  have c6 : Real.cos (2 * Real.pi * ((6 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) = 0 := by
    rw [show 2 * Real.pi * ((6 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = Real.pi / 2 + Real.pi by push_cast; ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  have t0 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have t1 : Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = -(1 / 2) := by
    rw [← t0]; congr 1; push_cast; ring
  have t2 : Real.cos (2 * Real.pi * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = -(1 / 2) := by
    rw [← t0, ← Real.cos_two_pi_sub (2 * Real.pi / 3)]; congr 1; push_cast; ring
  rw [Fin.sum_univ_three, show coneOrder 0 = 8 from rfl, show coneOrder 1 = 3 from rfl,
    show coneOrder 2 = 2 from rfl, show Finset.Ico 1 8 = ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) by decide,
    show Finset.Ico 1 3 = ({1, 2} : Finset ℕ) by decide, show Finset.Ico 1 2 = ({1} : Finset ℕ) by decide]
  simp [w2Trace, c2, c4, c6, t1, t2, -Nat.cast_ofNat, -Nat.cast_one]
  push_cast
  ring

/-- Elliptic kernel of the two-dimensional representation. -/
def w2Kernel (x : ℝ) : ℝ := 1 / 2 * kα 0 x + 1 / 4 * kα (-1) x - 2 / 3 * kα (-(1 / 2)) x

theorem w2Kernel_le (x : ℝ) : w2Kernel x ≤ 13 / 72 := by
  have hu : 1 ≤ Real.cosh x := Real.one_le_cosh x
  have a := kα_le (α := 0) (by norm_num) (by norm_num) x
  have b := kα_le (α := -1) le_rfl (by norm_num) x
  have c : 2 / 3 * kα 0 x ≤ kα (-(1 / 2)) x := by
    rw [kα, kα, sub_zero, sub_neg_eq_add, ← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [Real.cosh_pos (x / 2)]
  norm_num at a b
  unfold w2Kernel
  linarith

theorem w2_cap (f : ℝ → ℝ) (I : ℝ) (hc : Continuous f) (h0 : ∀ x, 0 ≤ f x) (hz : ∀ x, 6 / 5 ≤ |x| → f x = 0)
    (htotal : (∫ x in Ioi (0 : ℝ), f x) = 1 / 2) (hI : I < 35 / 36) :
    2 / 3 * I + (∫ x in Ioi (0 : ℝ), f x * w2Kernel x) < 911 / 1152 := by
  have hm {g : ℝ → ℝ} (hg : Continuous g) : Integrable fun x => f x * g x := by
    refine (hc.mul hg).integrable_of_hasCompactSupport
      (HasCompactSupport.intro' (isCompact_Icc (a := -(6 / 5 : ℝ)) (b := 6 / 5)) isClosed_Icc fun x hx => ?_)
    simp [hz x (le_of_not_ge fun h => hx (abs_le.1 h))]
  have hk : Continuous w2Kernel := by
    have a := continuous_kα (by norm_num : (0 : ℝ) < 1)
    have b := continuous_kα (by norm_num : (-1 : ℝ) < 1)
    have c := continuous_kα (by norm_num : (-(1 / 2) : ℝ) < 1)
    unfold w2Kernel
    fun_prop
  have h : (∫ x in Ioi (0 : ℝ), f x * w2Kernel x) ≤ ∫ x in Ioi (0 : ℝ), f x * (13 / 72) :=
    setIntegral_mono (hm hk).integrableOn (hm continuous_const).integrableOn
      fun x => mul_le_mul_of_nonneg_left (w2Kernel_le x) (h0 x)
  rw [integral_mul_const, htotal] at h
  linarith

end Bolza.SpectralTrace.PlaneTestMargins

#print axioms Bolza.SpectralTrace.PlaneTestMargins.w2_sum
#print axioms Bolza.SpectralTrace.PlaneTestMargins.w2Kernel_le
#print axioms Bolza.SpectralTrace.PlaneTestMargins.w2_cap
