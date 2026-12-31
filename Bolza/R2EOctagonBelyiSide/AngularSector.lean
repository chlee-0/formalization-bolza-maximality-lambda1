/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.CompactBisectors
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Maximizing the axial coordinate determines the two radial boundary pairings. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.AngularSector

open scoped UpperHalfPlane MatrixGroups
open Bolza.R2AOctagonGenerators.MatrixBase (R theta rotation_pow)
open Bolza.R2EOctagonBelyiSide.Action (r triangleGroup)
open Bolza.R2EOctagonBelyiSide.CompactBisectors (axisRatio axisRatio_rotation direction modulusSq)
open ThinPartUniformizingAction (nativeSL2)

def angular (j : ℕ) (x y : ℝ) : ℝ :=
  Real.cos ((j : ℝ) * Real.pi / 4) * y + Real.sin ((j : ℝ) * Real.pi / 4) * x

theorem axisRatio_power (j : ℕ) (z : ℍ) :
    axisRatio ((↑(r ^ j) : ℍ ≃ᵢ ℍ) z) =
      angular j (2 * z.re) (modulusSq z - 1) / (modulusSq z + 1) := by
  rw [Subgroup.coe_pow]
  change axisRatio ((nativeSL2 R ^ j) z) = _
  rw [← map_pow, R, rotation_pow, axisRatio_rotation, direction, angular, theta,
    show 2 * ((j : ℝ) * (Real.pi / 8)) = (j : ℝ) * Real.pi / 4 by ring]

local notation "s" => Real.sqrt 2 / 2
local notation "b" => Real.sqrt 2 - 1

private theorem angular_one (x y : ℝ) : angular 1 x y = s * (y + x) := by
  simp [angular, Real.cos_pi_div_four, Real.sin_pi_div_four] <;> ring

private theorem angular_two (x y : ℝ) : angular 2 x y = x := by
  unfold angular
  rw [show ((2 : ℕ) : ℝ) * Real.pi / 4 = Real.pi / 2 by norm_num <;> ring]
  simp

private theorem angular_three (x y : ℝ) : angular 3 x y = s * (-y + x) := by
  unfold angular
  rw [show ((3 : ℕ) : ℝ) * Real.pi / 4 = Real.pi - Real.pi / 4 by norm_num <;> ring,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

private theorem angular_four (x y : ℝ) : angular 4 x y = -y := by
  unfold angular
  rw [show ((4 : ℕ) : ℝ) * Real.pi / 4 = Real.pi by norm_num <;> ring]
  simp

private theorem angular_five (x y : ℝ) : angular 5 x y = s * (-y - x) := by
  unfold angular
  rw [show ((5 : ℕ) : ℝ) * Real.pi / 4 = Real.pi / 4 + Real.pi by norm_num <;> ring,
    Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

private theorem angular_six (x y : ℝ) : angular 6 x y = -x := by
  unfold angular
  rw [show ((6 : ℕ) : ℝ) * Real.pi / 4 = Real.pi / 2 + Real.pi by norm_num <;> ring,
    Real.cos_add_pi, Real.sin_add_pi]
  simp

private theorem angular_seven (x y : ℝ) : angular 7 x y = s * (y - x) := by
  unfold angular
  rw [show ((7 : ℕ) : ℝ) * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 by norm_num <;> ring,
    Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

theorem angular_max_and_eq {j : ℕ} (hj : j < 8) {x y : ℝ} (hy : 0 < y) (hw : |x| ≤ b * y) :
    angular j x y ≤ y ∧ (angular j x y = y →
      j = 0 ∨ (j = 1 ∧ x = b * y) ∨ (j = 7 ∧ x = -(b * y))) := by
  obtain ⟨hL, hR⟩ := abs_le.mp hw
  have hs : 0 < s := by positivity
  have hb : b < 1 := by
    have hn := Real.sqrt_nonneg (2 : ℝ)
    nlinarith only [Bolza.BolzaQuaternionOrder.sqrt2_mul, hn, sq_nonneg (Real.sqrt 2 - 1)]
  have hby : b * y < y := by simpa only [one_mul] using mul_lt_mul_of_pos_right hb hy
  have hx : x < y := hR.trans_lt hby
  have hnx : -x < y := by linarith only [hL, hby]
  have hsum : s * (y + b * y) = y := by
    linear_combination (y / 2) * Bolza.BolzaQuaternionOrder.sqrt2_mul
  have hplus : s * (y + x) ≤ y :=
    (mul_le_mul_of_nonneg_left (show y + x ≤ y + b * y by linarith only [hR]) hs.le).trans_eq hsum
  have hminus : s * (y - x) ≤ y :=
    (mul_le_mul_of_nonneg_left (show y - x ≤ y + b * y by linarith only [hL]) hs.le).trans_eq hsum
  interval_cases j
  · simp [angular]
  · rw [angular_one]
    refine ⟨hplus, fun he => Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
    have hq := mul_left_cancel₀ hs.ne' (he.trans hsum.symm)
    linarith only [hq]
  · rw [angular_two]
    exact ⟨hx.le, fun he => (hx.ne he).elim⟩
  · rw [angular_three]
    have hl := (mul_nonpos_of_nonneg_of_nonpos hs.le (show -y + x ≤ 0 by linarith only [hx])).trans_lt hy
    exact ⟨hl.le, fun he => (hl.ne he).elim⟩
  · rw [angular_four]
    have hl : -y < y := (neg_neg_of_pos hy).trans hy
    exact ⟨hl.le, fun he => (hl.ne he).elim⟩
  · rw [angular_five]
    have hl := (mul_nonpos_of_nonneg_of_nonpos hs.le (show -y - x ≤ 0 by linarith only [hnx])).trans_lt hy
    exact ⟨hl.le, fun he => (hl.ne he).elim⟩
  · rw [angular_six]
    exact ⟨hnx.le, fun he => (hnx.ne he).elim⟩
  · rw [angular_seven]
    refine ⟨hminus, fun he => Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
    have hq := mul_left_cancel₀ hs.ne' (he.trans hsum.symm)
    linarith only [hq]

end Bolza.R2EOctagonBelyiSide.AngularSector
