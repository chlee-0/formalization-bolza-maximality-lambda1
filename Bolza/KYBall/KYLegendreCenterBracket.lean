/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYLegendreWeightEnclosures

/-! The radius and squared-distance bounds for a symmetric sign bracket.
The integer rule table can use its center and radius directly. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYLegendreCenterBracket

open Set Polynomial
open ThinPartVertexLegendreOrthogonality (ordinary)
open ThinPartVertexLegendreQuadrature (weight)
open ThinPartVertexLegendreRoots (nodes)
open KYLegendreWeightEnclosures (rule_node_weight_of_bracket)

/-- A centered bracket determines an exact node and encloses its integral
weight. The lower guard uses the distance of the bracket from zero. -/
theorem rule_node_weight_of_center (n : ℕ) (hn : 0 < n) (c r L U wl wh : ℝ)
    (hr : 0 < r) (hR : |c| + r < 1) (hL : 0 < L)
    (hs : (ordinary n).eval (c - r) * (ordinary n).eval (c + r) < 0)
    (hd : ∀ t ∈ Icc (c - r) (c + r), L ≤ |(ordinary n).derivative.eval t| ∧
      |(ordinary n).derivative.eval t| ≤ U)
    (hlo : wl ≤ 2 / ((1 - (max (|c| - r) 0) ^ 2) * U ^ 2))
    (hhi : 2 / ((1 - (|c| + r) ^ 2) * L ^ 2) ≤ wh) :
    ∃ j : Fin n, nodes n j ∈ Ioo (c - r) (c + r) ∧
      weight n (nodes n) j ∈ Icc wl wh := by
  have hm (t : ℝ) (ht : t ∈ Icc (c - r) (c + r)) :
      (max (|c| - r) 0) ^ 2 ≤ t ^ 2 := by
    have hdist : |c - t| ≤ r := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hinner : |c| - r ≤ |t| := by
      linarith only [abs_sub_abs_le_abs_sub c t, hdist]
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le hinner (abs_nonneg _)) 2
  have hm_lt : max (|c| - r) 0 < 1 :=
    max_lt (by linarith only [hR, hr]) zero_lt_one
  have hm₁ : (max (|c| - r) 0) ^ 2 < 1 := by
    simpa only [one_pow] using
      pow_lt_pow_left₀ hm_lt (le_max_right _ _) (show (2 : ℕ) ≠ 0 by decide)
  exact rule_node_weight_of_bracket n hn (c - r) (c + r) (|c| + r) L U
    ((max (|c| - r) 0) ^ 2) wl wh
    (by linarith only [hr]) hs ⟨add_nonneg (abs_nonneg _) hr.le, hR⟩ hL
    (by linarith only [neg_abs_le c]) (by linarith only [le_abs_self c])
    hd hm hm₁ hlo hhi

end Bolza.KYBall.KYLegendreCenterBracket

#print axioms Bolza.KYBall.KYLegendreCenterBracket.rule_node_weight_of_center
