/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.LocalMaximalityL2Chain
import Bolza.KYBall.AreaRankOne

noncomputable section

namespace Bolza.KYBall.AreaResponseL2

open MeasureTheory
open scoped ENNReal InnerProductSpace

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

theorem real_inner_integral (f g : Lp ℝ 2 μ) :
    inner ℝ f g = ∫ p, f p * g p ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun _ => by simp [mul_comm])

theorem norm_of_ae (f : Lp ℝ 2 μ) (g : X → ℝ) (hg : (f : X → ℝ) =ᵐ[μ] g) :
    ‖f‖ = Real.sqrt (∫ p, g p ^ 2 ∂μ) := by
  have he : (∫ p, g p ^ 2 ∂μ) = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, real_inner_integral]
    apply integral_congr_ae
    filter_upwards [hg] with p hp
    rw [← hp, pow_two]
  rw [he, Real.sqrt_sq (norm_nonneg _)]

section Center

variable [IsFiniteMeasure μ]

private def one : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ => 1)

private theorem one_ae : (one μ : X → ℝ) =ᵐ[μ] fun _ => 1 :=
  (memLp_const (1 : ℝ)).coeFn_toLp

private theorem inner_one (f : Lp ℝ 2 μ) :
    inner ℝ (one μ) f = ∫ p, f p ∂μ := by
  rw [real_inner_integral]
  apply integral_congr_ae
  filter_upwards [one_ae μ] with p hp
  rw [hp, one_mul]

/-- Project away the constant function when its squared norm is the area `a`. -/
def center (a : ℝ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  ContinuousLinearMap.id ℝ _ - a⁻¹ • InnerProductSpace.rankOne ℝ (one μ) (one μ)

theorem center_apply (a : ℝ) (f : Lp ℝ 2 μ) :
    center μ a f = f - ((∫ p, f p ∂μ) / a) • one μ := by
  simp [center, inner_one, smul_smul, div_eq_mul_inv, mul_comm]

theorem center_ae (a : ℝ) (f : Lp ℝ 2 μ) :
    (center μ a f : X → ℝ) =ᵐ[μ] fun p => f p - (∫ q, f q ∂μ) / a := by
  rw [center_apply]
  filter_upwards [Lp.coeFn_sub f (((∫ q, f q ∂μ) / a) • one μ),
    Lp.coeFn_smul ((∫ q, f q ∂μ) / a) (one μ), one_ae μ] with p hp hs ho
  simp only [hp, hs, ho, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one]

theorem center_symm (a : ℝ) (f g : Lp ℝ 2 μ) :
    inner ℝ (center μ a f) g = inner ℝ f (center μ a g) := by
  rw [center_apply, center_apply, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm (one μ) f,
    inner_one μ g, inner_one μ f]
  ring

theorem center_fixed (a : ℝ) (f : Lp ℝ 2 μ) (hf : (∫ p, f p ∂μ) = 0) :
    center μ a f = f := by rw [center_apply, hf, zero_div, zero_smul, sub_zero]

theorem center_mean (a : ℝ) (ha : a ≠ 0) (harea : (∫ _ : X, (1 : ℝ) ∂μ) = a)
    (f : Lp ℝ 2 μ) : (∫ p, center μ a f p ∂μ) = 0 := by
  have hf : Integrable (f : X → ℝ) μ := (Lp.memLp f).integrable (by norm_num)
  rw [integral_congr_ae (center_ae μ a f), integral_sub hf (integrable_const _)]
  have hs : (∫ _ : X, (∫ q, f q ∂μ) / a ∂μ) = (∫ q, f q ∂μ) := by
    calc
      _ = ∫ _ : X, ((∫ q, f q ∂μ) / a) * 1 ∂μ := by simp only [mul_one]
      _ = _ := by rw [integral_const_mul, harea, div_mul_cancel₀ _ ha]
  rw [hs, sub_self]

end Center

private def mulLinear (a : X → ℝ) (ha : MemLp a ∞ μ) : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun := LocalMaximalityL2Chain.multiply a ha
  map_add' f g := by
    apply Lp.ext
    filter_upwards [LocalMaximalityL2Chain.multiply_ae a ha (f + g), Lp.coeFn_add f g,
      Lp.coeFn_add (LocalMaximalityL2Chain.multiply a ha f) (LocalMaximalityL2Chain.multiply a ha g),
      LocalMaximalityL2Chain.multiply_ae a ha f, LocalMaximalityL2Chain.multiply_ae a ha g]
      with p hfg hsum hadd hf hg
    simp only [hfg, hsum, hadd, Pi.add_apply, hf, hg, mul_add]
  map_smul' r f := by
    apply Lp.ext
    filter_upwards [LocalMaximalityL2Chain.multiply_ae a ha (r • f), Lp.coeFn_smul r f,
      Lp.coeFn_smul r (LocalMaximalityL2Chain.multiply a ha f),
      LocalMaximalityL2Chain.multiply_ae a ha f] with p hrf hs ha' hf
    simp only [hrf, hs, ha', Pi.smul_apply, smul_eq_mul, hf, RingHom.id_apply]
    ring

/-- Bounded multiplication by the reciprocal conformal weight. -/
def multiplier (a : X → ℝ) (ha : MemLp a ∞ μ) (hbound : ∀ᵐ p ∂μ, ‖a p‖ ≤ 1) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (mulLinear μ a ha).mkContinuous 1
    (fun f => LocalMaximalityL2Chain.multiply_norm a ha f 1 hbound)

theorem multiplier_ae (a : X → ℝ) (ha : MemLp a ∞ μ) (hbound : ∀ᵐ p ∂μ, ‖a p‖ ≤ 1)
    (f : Lp ℝ 2 μ) :
    (multiplier μ a ha hbound f : X → ℝ) =ᵐ[μ] fun p => a p * f p :=
  LocalMaximalityL2Chain.multiply_ae a ha f

theorem multiplier_symm (a : X → ℝ) (ha : MemLp a ∞ μ) (hbound : ∀ᵐ p ∂μ, ‖a p‖ ≤ 1)
    (f g : Lp ℝ 2 μ) :
    inner ℝ (multiplier μ a ha hbound f) g = inner ℝ f (multiplier μ a ha hbound g) := by
  rw [real_inner_integral, real_inner_integral]
  apply integral_congr_ae
  filter_upwards [multiplier_ae μ a ha hbound f, multiplier_ae μ a ha hbound g] with p hf hg
  rw [hf, hg]
  ring

theorem multiplier_bounds (a : X → ℝ) (ha : MemLp a ∞ μ) (hbound : ∀ᵐ p ∂μ, ‖a p‖ ≤ 1)
    (c : ℝ) (hlo : ∀ᵐ p ∂μ, c ≤ a p) (hhi : ∀ᵐ p ∂μ, a p ≤ 1) (f : Lp ℝ 2 μ) :
    c * ‖f‖ ^ 2 ≤ inner ℝ (multiplier μ a ha hbound f) f ∧
      inner ℝ (multiplier μ a ha hbound f) f ≤ ‖f‖ ^ 2 := by
  have hq : inner ℝ (multiplier μ a ha hbound f) f = ∫ p, a p * f p ^ 2 ∂μ := by
    rw [real_inner_integral]
    apply integral_congr_ae
    filter_upwards [multiplier_ae μ a ha hbound f] with p hp
    rw [hp]
    ring
  have hi : Integrable (fun p => a p * f p ^ 2) μ := by
    simpa only [pow_two, mul_assoc] using LocalMaximalityL2Chain.weighted_integrable a ha f f
  have hf := (Lp.memLp f).integrable_sq
  rw [hq, ← real_inner_self_eq_norm_sq, real_inner_integral]
  simp only [← pow_two]
  constructor
  · rw [← integral_const_mul]
    apply integral_mono_ae (hf.const_mul c) hi
    filter_upwards [hlo] with p hp
    exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)
  · apply integral_mono_ae hi hf
    filter_upwards [hhi] with p hp
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (sq_nonneg (f p))

end Bolza.KYBall.AreaResponseL2
