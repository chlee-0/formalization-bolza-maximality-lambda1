/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring

@[expose] public section
set_option autoImplicit false

namespace Bolza.SpectralTrace.RadialUniquenessEstimate

open Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem norm_integral_le_linear {f : ℝ → E} {r C : ℝ} (hr : 0 ≤ r)
    (hf : ContinuousOn f (Icc 0 r)) (hbound : ∀ t ∈ Icc 0 r, ‖f t‖ ≤ C * t) :
    ‖∫ t in 0..r, f t‖ ≤ C * r ^ 2 / 2 := by
  have hlin : Continuous (fun t : ℝ => C * t) := continuous_const.mul continuous_id
  calc
    ‖∫ t in 0..r, f t‖ ≤ ∫ t in 0..r, ‖f t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hr
    _ ≤ ∫ t in 0..r, C * t := intervalIntegral.integral_mono_on hr
      (hf.norm.intervalIntegrable_of_Icc hr) (hlin.intervalIntegrable 0 r) hbound
    _ = C * r ^ 2 / 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring

/-- The integrated equation gives the bound `M * r * B / 2` for `‖g'(r)‖`.
Here `M` bounds the coefficient and `B` bounds `‖g‖` on `[0,r]`. -/
theorem norm_deriv_le_of_flux_eq_integral {g : ℝ → E} {a : ℝ → ℝ} {r M B : ℝ}
    (hr : 0 ≤ r) (hg : ContinuousOn g (Icc 0 r)) (ha : ContinuousOn a (Icc 0 r))
    (hg₀' : deriv g 0 = 0) (hM : ∀ t ∈ Icc 0 r, ‖a t‖ ≤ M)
    (hB : ∀ t ∈ Icc 0 r, ‖g t‖ ≤ B)
    (hflux : r • deriv g r = ∫ t in 0..r, (t * a t) • g t) :
    ‖deriv g r‖ ≤ M * r * B / 2 := by
  rcases eq_or_lt_of_le hr with hzero | hpos
  · subst r
    simp [hg₀']
  have hf : ContinuousOn (fun t => (t * a t) • g t) (Icc 0 r) :=
    (continuousOn_id.mul ha).smul hg
  have hb (t : ℝ) (ht : t ∈ Icc 0 r) : ‖(t * a t) • g t‖ ≤ (M * B) * t := by
    rw [norm_smul, norm_mul, Real.norm_eq_abs t, abs_of_nonneg ht.1, mul_assoc]
    calc
      t * (‖a t‖ * ‖g t‖) ≤ t * (M * B) := mul_le_mul_of_nonneg_left
        (mul_le_mul (hM t ht) (hB t ht) (norm_nonneg _) ((norm_nonneg _).trans (hM t ht))) ht.1
      _ = (M * B) * t := mul_comm _ _
  have hi := norm_integral_le_linear hr hf hb
  rw [← hflux, norm_smul, Real.norm_eq_abs r, abs_of_nonneg hr] at hi
  refine le_of_mul_le_mul_left ?_ hpos
  exact hi.trans_eq (by ring)

/-- Integrating the derivative bound gives the factor `M * r² / 4` at radius `r`. -/
theorem norm_le_of_norm_deriv_le {g : ℝ → E} {r M B : ℝ} (hr : 0 ≤ r)
    (hg : ContinuousOn g (Icc 0 r)) (hg' : ContinuousOn (deriv g) (Icc 0 r))
    (hderiv : ∀ t ∈ Ioo 0 r, HasDerivAt g (deriv g t) t) (hg₀ : g 0 = 0)
    (hbound : ∀ t ∈ Icc 0 r, ‖deriv g t‖ ≤ M * t * B / 2) :
    ‖g r‖ ≤ (M * r ^ 2 / 4) * B := by
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hg hderiv
    (hg'.intervalIntegrable_of_Icc hr)
  rw [hg₀, sub_zero] at heq
  rw [← heq]
  refine (norm_integral_le_linear (C := M * B / 2) hr hg' ?_).trans_eq (by ring)
  intro t ht
  exact (hbound t ht).trans_eq (by ring)

end Bolza.SpectralTrace.RadialUniquenessEstimate
