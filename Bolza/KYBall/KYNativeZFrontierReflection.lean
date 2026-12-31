/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZEllipseArc

/-! Reduce a conjugation-invariant frontier norm to the rational upper arcs. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierReflection

open Complex Set
open scoped ComplexConjugate
open ThinPartEllipseDomain (ellipse major)
open ThinPartEllipseFrontier (range_boundary boundary boundary_cartesian axes_pos)
open KYNativeZEllipseArc (arc upper_frontier_arc)

theorem conj_mem_frontier {r : ℝ} (hr : 1 < r) {z : ℂ}
    (hz : z ∈ frontier (ellipse 0 1 r)) : conj z ∈ frontier (ellipse 0 1 r) := by
  rw [← range_boundary 0 1 r zero_lt_one hr] at hz ⊢
  obtain ⟨θ, rfl⟩ := hz
  refine ⟨-θ, ?_⟩
  rw [boundary_cartesian 0 1 r (-θ) (by linarith), boundary_cartesian 0 1 r θ (by linarith)]
  apply Complex.ext
  · simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, zero_mul,
      sub_zero, add_zero, conj_re, Real.cos_neg]
  · simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, mul_one, mul_zero,
      add_zero, zero_add, conj_im, Real.sin_neg, mul_neg]

theorem frontier_norm_le {F : ℂ → ℂ} {r M : ℝ} (hr : 1 < r)
    (hReflect : ∀ z ∈ frontier (ellipse 0 1 r), ‖F (conj z)‖ = ‖F z‖)
    (hArc : ∀ (positive : Bool) u, u ∈ Icc (0 : ℝ) 1 → ‖F (arc r positive u)‖ ≤ M) :
    ∀ z ∈ frontier (ellipse 0 1 r), ‖F z‖ ≤ M := by
  intro z hz
  by_cases hIm : 0 ≤ z.im
  · obtain ⟨positive, u, hu, he⟩ := upper_frontier_arc hr hz hIm
    rw [he]
    exact hArc positive u hu
  · have hConj : 0 ≤ (conj z).im := by
      rw [conj_im]
      exact neg_nonneg.mpr (le_of_not_ge hIm)
    obtain ⟨positive, u, hu, he⟩ := upper_frontier_arc hr (conj_mem_frontier hr hz) hConj
    rw [← hReflect z hz, he]
    exact hArc positive u hu

theorem arc_side {r u : ℝ} (hr : 1 < r) (hu : u ∈ Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) ≤ (arc r true u).re ∧ (arc r false u).re ≤ 1 / 2 := by
  have hMajor := (axes_pos 0 1 r zero_lt_one hr).1.le
  have hSq : u ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hu.1 hu.2 2
  have h : 0 ≤ major 0 1 r * ((1 - u ^ 2) / (1 + u ^ 2)) :=
    mul_nonneg hMajor (div_nonneg (sub_nonneg.mpr hSq) (by positivity))
  constructor <;>
    simp only [arc, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero,
      zero_mul, sub_zero, add_zero, Bool.false_eq_true, ite_false, ite_true, one_mul,
      neg_one_mul, neg_mul] <;> linarith only [h]

end Bolza.KYBall.KYNativeZFrontierReflection

#print axioms Bolza.KYBall.KYNativeZFrontierReflection.frontier_norm_le
#print axioms Bolza.KYBall.KYNativeZFrontierReflection.arc_side
