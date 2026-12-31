/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalChordLine
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalBandCoordinates

open Set Metric Topology
open CutMeshPlanarNormalChordLine

/-- Rotate the secant into horizontal coordinates without changing the disk. -/
def secantTurn (p q : ℂ) (hpq : p ≠ q) : ℂ ≃ₜ ℂ := by
  let a : ℂ := (‖q - p‖ : ℂ) / (q - p)
  have hd : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have ha : a ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hd)) hd
  exact
    { toFun := fun z => z * a
      invFun := fun w => w / a
      left_inv := fun z => mul_div_cancel_right₀ z ha
      right_inv := fun w => div_mul_cancel₀ w ha
      continuous_toFun := continuous_id.mul continuous_const
      continuous_invFun := continuous_id.div_const _ }

/-- The latitude in the rotated disk at a given secant level. -/
def secantHeight (p q : ℂ) (t : ℝ) : ℝ :=
  ‖q - p‖ * (t + (p / (q - p)).im)

theorem secantTurn_norm {p q : ℂ} (hpq : p ≠ q) (z : ℂ) : ‖secantTurn p q hpq z‖ = ‖z‖ := by
  have hd : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hn : 0 < ‖q - p‖ := norm_pos_iff.mpr hd
  change ‖z * ((‖q - p‖ : ℂ) / (q - p))‖ = ‖z‖
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn, div_self hn.ne', mul_one]

theorem secantTurn_im {p q : ℂ} (hpq : p ≠ q) (z : ℂ) :
    (secantTurn p q hpq z).im = secantHeight p q (chordSide p q z) := by
  change (z * ((‖q - p‖ : ℂ) / (q - p))).im = _
  rw [← mul_div_assoc, ← div_mul_eq_mul_div₀]
  simp only [secantHeight, chordSide, sub_div, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_add] <;> ring

/-- A level that meets the open disk has strictly positive horizontal
half-width in the rotated coordinates. -/
theorem secantHeight_square_lt_one {p q z : ℂ} (hpq : p ≠ q) (hz : z ∈ ball (0 : ℂ) 1) :
    (secantHeight p q (chordSide p q z)) ^ 2 < 1 := by
  let w := secantTurn p q hpq z
  have hn : ‖w‖ < 1 := (secantTurn_norm hpq z).trans_lt (mem_ball_zero_iff.mp hz)
  have hpos := mul_pos (sub_pos.mpr hn) (add_pos_of_pos_of_nonneg (zero_lt_one : (0 : ℝ) < 1) (norm_nonneg w))
  have hsq : ‖w‖ ^ 2 < 1 := by nlinarith only [hpos]
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  have hi : w.im ^ 2 < 1 := by nlinarith only [hsq, sq_nonneg w.re]
  change (secantTurn p q hpq z).im ^ 2 < 1 at hi
  rwa [secantTurn_im hpq z] at hi

end Bolza.CutMeshPlanarNormalBandCoordinates
