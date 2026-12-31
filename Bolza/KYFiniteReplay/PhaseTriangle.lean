/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.PhaseTriangle

open scoped BigOperators

noncomputable section

/-- The endpoints and the intersection of the two tangents, in radians. -/
def vertex (a b : ℝ) : Fin 3 → ℝ × ℝ :=
  ![(Real.cos a, Real.sin a), (Real.cos b, Real.sin b),
    ((Real.cos a + Real.cos b) / (1 + Real.cos (b - a)),
     (Real.sin a + Real.sin b) / (1 + Real.cos (b - a)))]

private theorem centered_weights (d s : ℝ) (hd : 0 < d) (hdπ : d < Real.pi / 2)
    (hs : |s| ≤ d) :
    ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y + z = 1 ∧
      (x + y) * Real.cos d + z * (1 / Real.cos d) = Real.cos s ∧
      (y - x) * Real.sin d = Real.sin s := by
  let c := Real.cos d
  let t := Real.sin d
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hdπ⟩
  have ht : 0 < t := Real.sin_pos_of_pos_of_lt_pi hd (by linarith [Real.pi_pos])
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  have hct : t ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq d
  have hcos : c ≤ Real.cos s := by
    rw [← Real.cos_abs s]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hs
  let x := (1 - (c * Real.cos s + t * Real.sin s)) / (2 * t ^ 2)
  let y := (1 - (c * Real.cos s - t * Real.sin s)) / (2 * t ^ 2)
  let z := c * (Real.cos s - c) / t ^ 2
  have hx : 0 ≤ x := by
    apply div_nonneg _ (by positivity)
    change 0 ≤ 1 - (Real.cos d * Real.cos s + Real.sin d * Real.sin s)
    rw [← Real.cos_sub]
    exact sub_nonneg.mpr (Real.cos_le_one _)
  have hy : 0 ≤ y := by
    apply div_nonneg _ (by positivity)
    change 0 ≤ 1 - (Real.cos d * Real.cos s - Real.sin d * Real.sin s)
    rw [← Real.cos_add]
    exact sub_nonneg.mpr (Real.cos_le_one _)
  have hxy : x + y = (1 - c * Real.cos s) / t ^ 2 := by
    dsimp only [x, y]
    field_simp [ht.ne'] <;> ring
  refine ⟨x, y, z, hx, hy, div_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hcos)) ht2.le,
    ?_, ?_, ?_⟩
  · rw [hxy]
    dsimp only [z]
    rw [← add_div, div_eq_iff ht2.ne']
    linarith only [hct]
  · rw [hxy]
    have hz' : z * (1 / c) = (Real.cos s - c) / t ^ 2 := by
      dsimp only [z]
      field_simp [hc.ne', ht.ne']
      <;> ring
    change (1 - c * Real.cos s) / t ^ 2 * c + z * (1 / c) = _
    rw [hz']
    calc
      _ = Real.cos s * ((1 - c ^ 2) / t ^ 2) := by ring
      _ = _ := by rw [show 1 - c ^ 2 = t ^ 2 by linarith only [hct], div_self ht2.ne', mul_one]
  · dsimp only [x, y]
    field_simp [ht.ne']
    <;> ring

/-- The closed arc is a convex combination of the three phase vertices.
The degenerate interval uses its left endpoint only. -/
theorem arc_weights {a b u : ℝ} (ha : a ≤ u) (hb : u ≤ b) (hwidth : b - a < Real.pi) :
    ∃ w : Fin 3 → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
      (∑ j, w j * (vertex a b j).1) = Real.cos u ∧
      (∑ j, w j * (vertex a b j).2) = Real.sin u := by
  by_cases h : a = b
  · have hu : u = a := le_antisymm (hb.trans_eq h.symm) ha
    subst u
    refine ⟨![1, 0, 0], ?_, ?_, ?_, ?_⟩
    · intro j
      fin_cases j <;> norm_num
    · norm_num [Fin.sum_univ_three]
    · simp [Fin.sum_univ_three, vertex]
    · simp [Fin.sum_univ_three, vertex]
  let m := (a + b) / 2
  let d := (b - a) / 2
  let s := u - m
  have hd : 0 < d := by dsimp only [d]; linarith only [lt_of_le_of_ne (ha.trans hb) h]
  have hdπ : d < Real.pi / 2 := by dsimp only [d]; linarith only [hwidth]
  have hs : |s| ≤ d := by rw [abs_le]; dsimp only [s, m, d]; constructor <;> linarith
  have ha' : a = m - d := by dsimp only [m, d]; ring
  have hb' : b = m + d := by dsimp only [m, d]; ring
  have hu' : u = m + s := by dsimp only [s]; ring
  have hc : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hdπ⟩
  have hden : 1 + Real.cos (b - a) = 2 * Real.cos d ^ 2 := by
    rw [show b - a = 2 * d by dsimp only [d]; ring, Real.cos_two_mul]
    linarith only [Real.sin_sq_add_cos_sq d]
  have htopC : (Real.cos a + Real.cos b) / (1 + Real.cos (b - a)) =
      Real.cos m * (1 / Real.cos d) := by
    rw [hden, show Real.cos a = Real.cos (m - d) by rw [← ha'],
      show Real.cos b = Real.cos (m + d) by rw [← hb'], Real.cos_sub, Real.cos_add]
    field_simp [hc.ne']
    <;> ring
  have htopS : (Real.sin a + Real.sin b) / (1 + Real.cos (b - a)) =
      Real.sin m * (1 / Real.cos d) := by
    rw [hden, show Real.sin a = Real.sin (m - d) by rw [← ha'],
      show Real.sin b = Real.sin (m + d) by rw [← hb'], Real.sin_sub, Real.sin_add]
    field_simp [hc.ne']
    <;> ring
  obtain ⟨x, y, z, hx, hy, hz, hsum, hC, hS⟩ := centered_weights d s hd hdπ hs
  refine ⟨![x, y, z], ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> assumption
  · simpa [Fin.sum_univ_three] using hsum
  · simp [Fin.sum_univ_three, vertex, htopC]
    rw [ha', hb', hu', Real.cos_sub, Real.cos_add, Real.cos_add]
    linear_combination Real.cos m * hC - Real.sin m * hS
  · simp [Fin.sum_univ_three, vertex, htopS]
    rw [ha', hb', hu', Real.sin_sub, Real.sin_add, Real.sin_add]
    linear_combination Real.sin m * hC + Real.cos m * hS

/-- The denominator used by the outward interval quotient stays above zero. -/
theorem denominator_ge_one {a b : ℝ} (hab : a ≤ b) (hwidth : b - a ≤ Real.pi / 2) :
    1 ≤ 1 + (Real.cos a * Real.cos b + Real.sin a * Real.sin b) := by
  rw [← Real.cos_sub]
  have h := Real.cos_nonneg_of_mem_Icc
    (show a - b ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith only [hwidth], by linarith only [hab, Real.pi_pos]⟩)
  linarith only [h]

theorem twist_weights {a b u : ℝ} (ha : a ≤ u) (hb : u ≤ b) (hwidth : b - a ≤ 1 / 2) :
    ∃ w : Fin 3 → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
      (∑ j, w j * (vertex (Real.pi * a) (Real.pi * b) j).1) = Real.cos (Real.pi * u) ∧
      (∑ j, w j * (vertex (Real.pi * a) (Real.pi * b) j).2) = Real.sin (Real.pi * u) := by
  apply arc_weights (mul_le_mul_of_nonneg_left ha Real.pi_pos.le)
    (mul_le_mul_of_nonneg_left hb Real.pi_pos.le)
  have h := mul_le_mul_of_nonneg_left hwidth Real.pi_pos.le
  linarith only [h, Real.pi_pos]

end

end Bolza.KYFiniteReplay.PhaseTriangle

#print axioms Bolza.KYFiniteReplay.PhaseTriangle.arc_weights
#print axioms Bolza.KYFiniteReplay.PhaseTriangle.denominator_ge_one
#print axioms Bolza.KYFiniteReplay.PhaseTriangle.twist_weights
