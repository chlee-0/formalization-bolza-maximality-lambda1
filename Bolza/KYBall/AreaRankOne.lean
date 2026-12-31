/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Bolza.KYBall.AreaRankOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The rank-one area response. For a zero response vector this is the zero map. -/
def response (d ψ : E) : E →L[ℝ] E :=
  (-inner ℝ d ψ)⁻¹ • InnerProductSpace.rankOne ℝ ψ ψ

theorem response_apply (d ψ f : E) :
    response d ψ f = (inner ℝ ψ f / (-inner ℝ d ψ)) • ψ := by
  simp [response, div_eq_mul_inv, smul_smul, mul_comm]

theorem response_symm (d ψ x y : E) :
    inner ℝ (response d ψ x) y = inner ℝ x (response d ψ y) := by
  simp only [response_apply, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm x ψ]
  ring

private theorem denominator_pos (d ψ : E) (b : ℝ) (hb : 0 < b)
    (hpair : b * ‖ψ‖ ^ 2 ≤ -inner ℝ d ψ) (hψ : ψ ≠ 0) :
    0 < -inner ℝ d ψ :=
  (mul_pos hb (pow_pos (norm_pos_iff.mpr hψ) 2)).trans_le hpair

theorem neg_response_eq (d ψ : E) (b : ℝ) (hb : 0 < b)
    (hpair : b * ‖ψ‖ ^ 2 ≤ -inner ℝ d ψ) :
    ψ = -response d ψ d := by
  by_cases hψ : ψ = 0
  · simp [hψ, response_apply]
  · have hden := denominator_pos d ψ b hb hpair hψ
    have he : inner ℝ ψ d / (-inner ℝ d ψ) = -1 := by
      apply (div_eq_iff hden.ne').mpr
      rw [real_inner_comm d ψ]
      ring
    rw [response_apply, he, neg_one_smul, neg_neg]

private theorem response_quadratic (d ψ f : E) :
    inner ℝ (response d ψ f) f = (inner ℝ ψ f) ^ 2 / (-inner ℝ d ψ) := by
  rw [response_apply, real_inner_smul_left]
  ring

private theorem inner_sq_le (ψ f : E) : (inner ℝ ψ f) ^ 2 ≤ ‖ψ‖ ^ 2 * ‖f‖ ^ 2 := by
  simpa only [sq_abs, mul_pow] using
    pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ψ f) 2

theorem response_bounds (d ψ : E) (b : ℝ) (hb : 0 < b)
    (hpair : b * ‖ψ‖ ^ 2 ≤ -inner ℝ d ψ) (f : E) :
    0 ≤ inner ℝ (response d ψ f) f ∧ inner ℝ (response d ψ f) f ≤ b⁻¹ * ‖f‖ ^ 2 := by
  by_cases hψ : ψ = 0
  · have hnonneg : 0 ≤ b⁻¹ * ‖f‖ ^ 2 := mul_nonneg (inv_nonneg.mpr hb.le) (sq_nonneg _)
    simpa [hψ, response_apply] using hnonneg
  · have hden := denominator_pos d ψ b hb hpair hψ
    rw [response_quadratic]
    refine ⟨div_nonneg (sq_nonneg _) hden.le, (div_le_iff₀ hden).mpr ?_⟩
    calc
      _ ≤ ‖ψ‖ ^ 2 * ‖f‖ ^ 2 := inner_sq_le ψ f
      _ = (b⁻¹ * ‖f‖ ^ 2) * (b * ‖ψ‖ ^ 2) := by field_simp [hb.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpair (by positivity)

end Bolza.KYBall.AreaRankOne
