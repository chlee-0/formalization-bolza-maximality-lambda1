/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCapHalfTurn

open Set Metric Topology

private def twist (a : ℝ → ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((a ‖z‖ : ℂ) * Complex.I) * z

private theorem norm_twist (a : ℝ → ℝ) (z : ℂ) : ‖twist a z‖ = ‖z‖ := by
  rw [twist, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem twist_continuous {a : ℝ → ℝ} (ha : Continuous a) : Continuous (twist a) :=
  (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (ha.comp continuous_norm)).mul_const Complex.I)).mul continuous_id

private theorem twist_inverse (a : ℝ → ℝ) (z : ℂ) :
    twist (fun t => -a t) (twist a z) = z := by
  change Complex.exp ((↑(-a ‖twist a z‖) : ℂ) * Complex.I) * twist a z = z
  rw [norm_twist, twist, ← mul_assoc, ← Complex.exp_add, Complex.ofReal_neg,
    neg_mul, neg_add_cancel, Complex.exp_zero, one_mul]

private def twistHomeomorph (a : ℝ → ℝ) (ha : Continuous a) : ℂ ≃ₜ ℂ where
  toFun := twist a
  invFun := twist (fun t => -a t)
  left_inv := twist_inverse a
  right_inv z := by simpa only [neg_neg] using twist_inverse (fun t => -a t) z
  continuous_toFun := twist_continuous ha
  continuous_invFun := twist_continuous ha.neg

private def angle (r R t : ℝ) : ℝ :=
  Real.pi * min 1 (max 0 ((R - t) / (R - r)))

private theorem angle_continuous (r R : ℝ) : Continuous (angle r R) :=
  continuous_const.mul (continuous_const.min (continuous_const.max
    ((continuous_const.sub continuous_id).div_const _)))

private theorem angle_inner {r R t : ℝ} (h : r < R) (ht : t ≤ r) :
    angle r R t = Real.pi := by
  have hle : 1 ≤ (R - t) / (R - r) :=
    (le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith only [ht])
  rw [angle, min_eq_left (hle.trans (le_max_right _ _)), mul_one]

private theorem angle_outer {r R t : ℝ} (h : r < R) (ht : R ≤ t) :
    angle r R t = 0 := by
  have hle : (R - t) / (R - r) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr h).le
  rw [angle, max_eq_left hle, min_eq_right zero_le_one, mul_zero]

/-- Rotate the inner disk by a half-turn, taper the angle through the
annulus, and fix the exterior pointwise. -/
theorem exists_supported_half_turn (m : ℂ) {r R : ℝ} (h : r < R) :
    ∃ H : ℂ ≃ₜ ℂ, (∀ z ∈ closedBall m r, H z = m + (m - z)) ∧
      ∀ z ∉ ball m R, H z = z := by
  let H := (Homeomorph.addLeft (-m)).trans
    ((twistHomeomorph (angle r R) (angle_continuous r R)).trans (Homeomorph.addLeft m))
  have happly (z : ℂ) : H z = m + twist (angle r R) (z - m) := by
    change m + twist (angle r R) (-m + z) = _
    rw [add_comm (-m) z, ← sub_eq_add_neg]
  refine ⟨H, ?_, ?_⟩
  · intro z hz
    have hr : ‖z - m‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hz
    rw [happly, twist, angle_inner h hr, Complex.exp_pi_mul_I]
    ring
  · intro z hz
    have hR : R ≤ ‖z - m‖ := by simpa only [mem_ball, dist_eq_norm, not_lt] using hz
    rw [happly, twist, angle_outer h hR, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    ring

private theorem norm_sub_midpoint (x y : ℂ) :
    ‖x - (x + y) / 2‖ = dist x y / 2 := by
  have h : x - (x + y) / 2 = (x - y) / 2 := by ring
  rw [h, norm_div, dist_eq_norm, Complex.norm_two]

/-- Move a nearby center within an open support disk. On a neighborhood
of the old center the map preserves distances from the marked center. -/
theorem exists_nearby_cap_move (x y : ℂ) {R : ℝ} (hR : 0 < R) (hxy : dist x y < R / 2) :
    ∃ H : ℂ ≃ₜ ℂ, H x = y ∧
      (∀ᶠ z in 𝓝 x, dist (H z) y = dist z x) ∧
      ∀ z ∉ ball x R, H z = z := by
  let m := (x + y) / 2
  have hx : dist x m < R / 4 := by
    rw [dist_eq_norm, norm_sub_midpoint]
    linarith only [hxy]
  obtain ⟨H, hinner, houter⟩ := exists_supported_half_turn m (show R / 4 < R / 2 by linarith)
  have hf (z : ℂ) (hz : z ∈ closedBall m (R / 4)) : H z - y = -(z - x) := by
    rw [hinner z hz]
    dsimp [m]
    ring
  have hball : ball m (R / 4) ∈ 𝓝 x := isOpen_ball.mem_nhds hx
  refine ⟨H, ?_, ?_, ?_⟩
  · apply sub_eq_zero.mp
    have hcenter := hf x (ball_subset_closedBall hx)
    simpa only [sub_self, neg_zero] using hcenter
  · filter_upwards [hball] with z hz
    rw [dist_eq_norm, dist_eq_norm, hf z (ball_subset_closedBall hz), norm_neg]
  · intro z hz
    apply houter
    intro h
    exact hz (mem_ball.mpr ((dist_triangle z m x).trans_lt (by
      have hzm : dist z m < R / 2 := h
      rw [dist_comm m x]
      linarith only [hx, hzm, hR])))

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCapHalfTurn
