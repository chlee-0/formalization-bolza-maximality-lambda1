/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThinPartEllipseFrontier

/-! The rational upper arcs used by the KY frontier split trees. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZEllipseArc

open Complex Set
open ThinPartEllipseDomain (major minor ellipse)
open ThinPartEllipseFrontier (axes_pos boundary_cartesian boundary_image)

def arc (r : ℝ) (positive : Bool) (u : ℝ) : ℂ :=
  ((1 / 2 + (if positive then 1 else -1) * major 0 1 r *
    ((1 - u ^ 2) / (1 + u ^ 2)) : ℝ) : ℂ) +
    ((minor 0 1 r * (2 * u / (1 + u ^ 2)) : ℝ) : ℂ) * I

private theorem unit_arc {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hCircle : x ^ 2 + y ^ 2 = 1) :
    ∃ u ∈ Icc (0 : ℝ) 1, (1 - u ^ 2) / (1 + u ^ 2) = x ∧
      2 * u / (1 + u ^ 2) = y := by
  have hDen : 0 < 1 + x := by linarith
  let u := y / (1 + x)
  have hy1 : y ≤ 1 := by nlinarith [sq_nonneg x]
  have hu : u ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hy hDen.le,
    (div_le_one hDen).mpr (by linarith)⟩
  have hSq : u ^ 2 = (1 - x) / (1 + x) := by
    dsimp only [u]
    rw [div_pow, show y ^ 2 = 1 - x ^ 2 by linarith]
    field_simp [hDen.ne'] <;> ring
  have hSum : 1 + u ^ 2 = 2 / (1 + x) := by
    rw [hSq]
    field_simp [hDen.ne'] <;> ring
  refine ⟨u, hu, ?_, ?_⟩
  · rw [hSum, hSq]
    field_simp [hDen.ne'] <;> ring
  · rw [hSum]
    dsimp only [u]
    field_simp [hDen.ne'] <;> ring

theorem upper_frontier_arc {r : ℝ} (hr : 1 < r) {z : ℂ}
    (hz : z ∈ frontier (ellipse 0 1 r)) (hIm : 0 ≤ z.im) :
    ∃ positive u, u ∈ Icc (0 : ℝ) 1 ∧ z = arc r positive u := by
  rw [← boundary_image 0 1 r zero_lt_one hr] at hz
  obtain ⟨θ, _, rfl⟩ := hz
  rw [boundary_cartesian 0 1 r θ (by linarith)] at hIm ⊢
  have hSin : 0 ≤ Real.sin θ := by
    have h := (axes_pos 0 1 r zero_lt_one hr).2
    have hIm' : 0 ≤ minor 0 1 r * Real.sin θ := by
      simpa only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re,
        mul_one, mul_zero, add_zero, zero_add] using hIm
    exact nonneg_of_mul_nonneg_right hIm' h
  have hCircle := Real.sin_sq_add_cos_sq θ
  by_cases hCos : 0 ≤ Real.cos θ
  · obtain ⟨u, hu, hx, hy⟩ := unit_arc hCos hSin (by linarith only [hCircle])
    exact ⟨true, u, hu, by simp [arc, hx, hy]⟩
  · have hNeg : 0 ≤ -Real.cos θ := by linarith
    obtain ⟨u, hu, hx, hy⟩ := unit_arc hNeg hSin (by rw [neg_sq]; linarith only [hCircle])
    refine ⟨false, u, hu, ?_⟩
    simp only [arc, hx, hy, Bool.false_eq_true, if_false, zero_add]
    ring

end Bolza.KYBall.KYNativeZEllipseArc

#print axioms Bolza.KYBall.KYNativeZEllipseArc.upper_frontier_arc
