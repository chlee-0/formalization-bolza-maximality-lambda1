/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace Bolza.KYBall.AreaOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The operator R + P m P, with the order taken on the projected space. -/
def areaOperator (R P m : E →L[ℝ] E) : E →L[ℝ] E := R + P.comp (m.comp P)

theorem areaOperator_symm (R P m : E →L[ℝ] E)
    (hR : ∀ x y, inner ℝ (R x) y = inner ℝ x (R y))
    (hP : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y))
    (hm : ∀ x y, inner ℝ (m (P x)) (P y) = inner ℝ (P x) (m (P y))) (x y : E) :
    inner ℝ (areaOperator R P m x) y = inner ℝ x (areaOperator R P m y) := by
  simp only [areaOperator, IsAddApply.add_apply, ContinuousLinearMap.comp_apply,
    inner_add_left, inner_add_right]
  rw [hR, hP, hm, ← hP x (m (P y))]

/-- Quadratic-form order on the vectors fixed by the orthogonal projection P. -/
theorem areaOperator_bounds (R P m : E →L[ℝ] E) (b c : ℝ)
    (hR : ∀ f, 0 ≤ inner ℝ (R f) f ∧ inner ℝ (R f) f ≤ b⁻¹ * ‖f‖ ^ 2)
    (hP : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y))
    (hm : ∀ f, P f = f → c * ‖f‖ ^ 2 ≤ inner ℝ (m f) f ∧ inner ℝ (m f) f ≤ ‖f‖ ^ 2)
    (f : E) (hf : P f = f) :
    c * ‖f‖ ^ 2 ≤ inner ℝ (areaOperator R P m f) f ∧
      inner ℝ (areaOperator R P m f) f ≤ (1 + 1 / b) * ‖f‖ ^ 2 := by
  simp only [areaOperator, IsAddApply.add_apply, ContinuousLinearMap.comp_apply,
    inner_add_left]
  rw [hP, hf, one_div, add_mul, one_mul]
  have hR' := hR f
  have hm' := hm f hf
  exact ⟨by linarith [hR'.1, hm'.1], by linarith [hR'.2, hm'.2]⟩

/-- Project the area equation using the identity of P on the mean-zero space. -/
theorem projected_response (R P m : E →L[ℝ] E) (d v w : E)
    (hd : P d = d) (hv : v = w + m d) (hresp : P v = -R d) :
    P w = -areaOperator R P m d := by
  rw [hv, map_add] at hresp
  change P w = -(R d + P (m (P d)))
  rw [hd]
  calc
    P w = (P w + P (m d)) - P (m d) := by abel
    _ = -(R d + P (m d)) := by rw [hresp]; abel

end Bolza.KYBall.AreaOperator
