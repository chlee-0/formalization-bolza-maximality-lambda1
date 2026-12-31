/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Rounding
import Mathlib.Order.Interval.Set.Basic

/-! Node and weight fitting. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.RuleFit

open Rounding (fl)

/-- One literal Legendre row in node units `2⁻⁹⁶` and weight units `2⁻⁴⁸`. -/
def Fit (t : Int × Int × Int) (x w : ℝ) : Prop :=
  x ∈ Set.Ioo ((t.1 : ℝ) / 2 ^ 96 - 1 / 2 ^ 96) ((t.1 : ℝ) / 2 ^ 96 + 1 / 2 ^ 96) ∧
    w ∈ Set.Icc ((t.2.1 : ℝ) / 2 ^ 48) ((t.2.2 : ℝ) / 2 ^ 48)

/-- A node-table enclosure in units `2⁻⁸⁰`. -/
structure Ba where
  n : ℤ
  e : ℕ

def Ba.In (b : Ba) (x : ℝ) : Prop := |2 ^ 80 * x - (b.n : ℝ)| ≤ (b.e : ℝ)

def In2 (b : Ba × Ba) (p : ℝ × ℝ) : Prop :=
  b.1.In p.1 ∧ b.2.In p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ 1

/-- balls for the node `(1 + x)/2` and the weight `w/2` -/
def rowBall (t : Int × Int × Int) : Ba × Ba :=
  (⟨(79228162514264337593543950336 + t.1) / ((131072 : Nat) : Int), 2⟩, ⟨(t.2.1 + t.2.2) * 1073741824, ((t.2.2 - t.2.1) * 1073741824).toNat⟩)

set_option maxRecDepth 4096 in
theorem rowBall_ok {t : Int × Int × Int} {x w : ℝ} (h : Fit t x w) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : In2 (rowBall t) ((1 + x) / 2, w / 2) := by
  obtain ⟨⟨a, b⟩, c, d⟩ := h
  refine ⟨?_, ?_, by linarith [hx.1], by linarith [hx.2]⟩
  · have f := abs_le.1 (fl (79228162514264337593543950336 + t.1) (d := 131072) (by norm_num))
    have scale_pos : (0 : ℝ) < 2 ^ 96 := pow_pos (by norm_num : (0 : ℝ) < 2) _
    have a := mul_lt_mul_of_pos_left a scale_pos
    have b := mul_lt_mul_of_pos_left b scale_pos
    rw [mul_sub, mul_div_cancel₀ _ scale_pos.ne', mul_div_cancel₀ _ scale_pos.ne'] at a
    rw [mul_add, mul_div_cancel₀ _ scale_pos.ne', mul_div_cancel₀ _ scale_pos.ne'] at b
    simp only [Ba.In, rowBall]
    generalize (79228162514264337593543950336 + t.1) / ((131072 : ℕ) : ℤ) = z at *
    push_cast at f ⊢
    rw [abs_le]
    norm_num at a b ⊢
    constructor <;> linarith [f.1, f.2]
  · have e : t.2.1 ≤ t.2.2 := by
      have := c.trans d; rw [div_le_div_iff_of_pos_right (by positivity)] at this; exact_mod_cast this
    rw [div_le_iff₀ (by positivity)] at c; rw [le_div_iff₀ (by positivity)] at d
    have g : ((((t.2.2 - t.2.1) * 1073741824).toNat : ℕ) : ℝ) = (t.2.2 - t.2.1) * 1073741824 := by
      have : (((t.2.2 - t.2.1) * 1073741824).toNat : ℤ) = (t.2.2 - t.2.1) * 1073741824 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    simp only [Ba.In, rowBall]
    rw [g, abs_le]
    push_cast
    norm_num at c d ⊢
    constructor <;> linarith

/-- Convert the literal rows to the enclosures used by the node checks,
keeping the order and the mapping of the rule to the unit interval. -/
theorem rowBalls_ok {n : ℕ} {leg : List (Int × Int × Int)} {nd wg : Fin n → ℝ}
    (hn : ∀ i, nd i ∈ Set.Icc (-1 : ℝ) 1)
    (hFit : List.Forall₂ (fun t i => Fit t (nd i) (wg i))
      leg (List.ofFn fun i : Fin n => i)) :
    List.Forall₂ In2 (leg.map rowBall)
      (List.ofFn fun i => ((1 + nd i) / 2, wg i / 2)) := by
  rw [show (List.ofFn fun i => ((1 + nd i) / 2, wg i / 2)) =
    (List.ofFn fun i : Fin n => i).map (fun i => ((1 + nd i) / 2, wg i / 2)) by
      rw [List.map_ofFn] <;> rfl,
    List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact hFit.imp fun t i h => rowBall_ok h (hn i)

end Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.RuleFit
