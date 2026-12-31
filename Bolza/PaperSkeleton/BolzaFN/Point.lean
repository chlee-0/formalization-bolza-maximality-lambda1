/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.WPLeaf
public import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The symmetric point in the actual WP box coordinates. All length twists
are measured from the selected seam feet in the closed-double convention. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN

open Real
open WPLeaf (bolzaLength bolzaRatio InCenteredBox CenteredKind)
open Theta (Lengths Triple Point twist)

/-- Cosh of the length of a slit, or half a cuff. -/
def C : ℝ := 1 + Real.sqrt 2
/-- Cosh of the physical twist. -/
def T : ℝ := (5 + 4 * Real.sqrt 2) / 7
def a : ℝ := Real.arcosh C
def x : ℝ := Real.arcosh T / 2

theorem root_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
theorem root_bounds : 4 / 3 < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 := by
  constructor <;> nlinarith [Real.sqrt_nonneg 2, root_sq]

theorem one_lt_T : 1 < T := by unfold T; linarith [root_bounds.1]
theorem T_lt_C : T < C := by unfold T C; linarith [root_bounds.1]
theorem one_lt_C : 1 < C := one_lt_T.trans T_lt_C
theorem a_pos : 0 < a := Real.arcosh_pos one_lt_C
theorem x_pos : 0 < x := half_pos (Real.arcosh_pos one_lt_T)
theorem cosh_a : Real.cosh a = C := Real.cosh_arcosh one_lt_C.le
theorem cosh_two_x : Real.cosh (2 * x) = T := by
  rw [show 2 * x = Real.arcosh T by unfold x; ring]
  exact Real.cosh_arcosh one_lt_T.le

theorem x_lt_half : x < a / 2 := by
  have ht : Real.cosh (2 * x) < Real.cosh a := by rw [cosh_two_x, cosh_a]; exact T_lt_C
  rw [Real.cosh_lt_cosh, abs_of_pos (mul_pos (by norm_num) x_pos), abs_of_pos a_pos] at ht
  linarith

theorem length_eq : bolzaLength = 2 * a := rfl
theorem length_pos : 0 < bolzaLength := by rw [length_eq]; exact mul_pos (by norm_num) a_pos
theorem twist_eq : bolzaLength * bolzaRatio = 2 * x := by
  change bolzaLength * (Real.arcosh T / bolzaLength) = 2 * (Real.arcosh T / 2)
  rw [mul_comm bolzaLength, div_mul_cancel₀ _ length_pos.ne']
  ring

theorem ratio_eq : bolzaRatio = x / a := by
  apply mul_left_cancel₀ length_pos.ne'
  rw [twist_eq, length_eq]
  rw [mul_assoc, mul_comm a, div_mul_cancel₀ _ a_pos.ne']

theorem ratio_range : 0 < bolzaRatio ∧ bolzaRatio < 1 / 2 := by
  rw [ratio_eq]
  exact ⟨div_pos x_pos a_pos, (div_lt_iff₀ a_pos).mpr (by linarith [x_lt_half])⟩

def lengths : Lengths := ⟨fun _ => bolzaLength, fun _ => length_pos⟩
theorem lengths_eq (i : Fin 3) : lengths.val i = 2 * a := rfl
def point : Point := ⟨lengths, fun _ => bolzaRatio⟩
def signed (e : ℝ) : Triple := fun _ => e * (2 * x)

theorem point_twist : twist point = signed 1 := by
  funext i
  change bolzaLength * bolzaRatio = 1 * (2 * x)
  rw [twist_eq, one_mul]

theorem mirror_twist : twist point.mirror = signed (-1) := by
  funext i
  change bolzaLength * (-bolzaRatio) = (-1) * (2 * x)
  rw [mul_neg, twist_eq, neg_one_mul]

theorem at_center (k : CenteredKind) : InCenteredBox k point := by
  intro i
  change |bolzaLength - bolzaLength| ≤ k.width.1 ∧ |bolzaRatio - bolzaRatio| ≤ k.width.2
  cases k <;> norm_num [CenteredKind.width]

/-- Double-angle conversion of the expression printed for the symmetric ratio. -/
theorem cosh_x_sq : Real.cosh x ^ 2 = 2 / 7 * (3 + Real.sqrt 2) := by
  have ht := cosh_two_x
  rw [Real.cosh_two_mul, Real.sinh_sq, T] at ht
  linarith

theorem ratio_radical :
    bolzaRatio = Real.arcosh (Real.sqrt (2 / 7 * (3 + Real.sqrt 2))) /
      Real.arcosh (1 + Real.sqrt 2) := by
  change bolzaRatio = Real.arcosh (Real.sqrt (2 / 7 * (3 + Real.sqrt 2))) / a
  rw [← cosh_x_sq, Real.sqrt_sq (Real.cosh_pos x).le, Real.arcosh_cosh x_pos.le, ratio_eq]

/-- In the rhombus, the foot distance y satisfies the squared right-triangle law.
The nonnegative branch is essential. -/
theorem foot_of_right_triangle {y : ℝ} (hy : 0 ≤ y)
    (h : Real.tanh y ^ 2 = Real.tanh (a / 2) ^ 2 / 2) : y = x := by
  have hrad : Real.tanh (a / 2) ^ 2 = Real.sqrt 2 - 1 := by
    have hh := WPNativeBolzaEvaluation.radius_sq
    change Real.tanh (2 * a / 4) ^ 2 = Real.sqrt 2 - 1 at hh
    rwa [show 2 * a / 4 = a / 2 by ring] at hh
  rw [hrad, Real.tanh_eq_sinh_div_cosh, div_pow, Real.sinh_sq] at h
  have he := (div_eq_iff (pow_ne_zero 2 (Real.cosh_pos y).ne')).mp h
  have hsq : Real.cosh y ^ 2 = 2 / 7 * (3 + Real.sqrt 2) := by
    have hpos : 0 < 3 - Real.sqrt 2 := by linarith [root_bounds.2]
    apply mul_left_cancel₀ hpos.ne'
    nlinarith only [he, root_sq]
  have hc : Real.cosh y = Real.cosh x :=
    (sq_eq_sq₀ (Real.cosh_pos y).le (Real.cosh_pos x).le).mp (hsq.trans cosh_x_sq.symm)
  exact Real.cosh_injOn hy x_pos.le hc

end Bolza.PaperSkeleton.BolzaFN
