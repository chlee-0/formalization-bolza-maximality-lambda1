/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesCrosscutRim
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesDiskScale

open Set Metric TauCeti
open G4TorusSidesCrosscutRim

/-- Send the unit disk to the round disk of center z and radius r. -/
def diskScale (z : ℂ) {r : ℝ} (hr : 0 < r) : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ (r : ℂ) (Complex.ofReal_ne_zero.mpr hr.ne')).trans (Homeomorph.addRight z)

theorem diskScale_dist (z w : ℂ) {r : ℝ} (hr : 0 < r) :
    dist (diskScale z hr w) z = r * ‖w‖ := by
  change dist ((r : ℂ) * w + z) z = r * ‖w‖
  rw [dist_eq_norm, add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]

theorem diskScale_mem_closed {z w : ℂ} {r : ℝ} (hr : 0 < r) :
    diskScale z hr w ∈ closedBall z r ↔ w ∈ Disk := by
  rw [mem_closedBall, diskScale_dist z w hr, mem_closedBall_zero_iff]
  exact ⟨fun h => le_of_mul_le_mul_left (h.trans_eq (mul_one r).symm) hr,
    fun h => (mul_le_mul_of_nonneg_left h hr.le).trans_eq (mul_one r)⟩

theorem diskScale_mem_open {z w : ℂ} {r : ℝ} (hr : 0 < r) :
    diskScale z hr w ∈ ball z r ↔ w ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball, diskScale_dist z w hr, mem_ball_zero_iff]
  exact ⟨fun h => lt_of_mul_lt_mul_left (h.trans_eq (mul_one r).symm) hr.le,
    fun h => (mul_lt_mul_of_pos_left h hr).trans_eq (mul_one r)⟩

private theorem diskScale_mem_rim {z w : ℂ} {r : ℝ} (hr : 0 < r) :
    diskScale z hr w ∈ sphere z r ↔ w ∈ Rim := by
  rw [mem_sphere, diskScale_dist z w hr, mem_sphere_zero_iff_norm]
  exact ⟨fun h => mul_left_cancel₀ hr.ne' (h.trans (mul_one r).symm),
    fun h => by rw [h, mul_one]⟩

/-- Transport a crosscut of a round disk to the normalized unit disk. -/
theorem normalized_crosscut {z a b : ℂ} {r : ℝ} (hr : 0 < r)
    (p : Path a b) (hp : p.IsCrosscut (ball z r)) :
    (p.map (diskScale z hr).symm.continuous).IsCrosscut (ball (0 : ℂ) 1) := by
  obtain ⟨hi, ha, hb, _⟩ := Path.isCrosscut_def.mp hp
  rw [frontier_ball z hr.ne'] at ha hb
  apply Path.isCrosscut_def.mpr
  rw [frontier_ball (0 : ℂ) one_ne_zero]
  refine ⟨(diskScale z hr).symm.injective.comp hi, ?_, ?_, ?_⟩
  · apply (diskScale_mem_rim hr).mp
    rwa [Homeomorph.apply_symm_apply]
  · apply (diskScale_mem_rim hr).mp
    rwa [Homeomorph.apply_symm_apply]
  · intro t ht
    change (diskScale z hr).symm (p t) ∈ ball (0 : ℂ) 1
    apply (diskScale_mem_open hr).mp
    rw [Homeomorph.apply_symm_apply]
    exact hp.mapsTo_interior ht

end Bolza.G4TorusSidesDiskScale
