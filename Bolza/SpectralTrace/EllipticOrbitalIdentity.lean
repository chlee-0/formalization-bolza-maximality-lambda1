/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.AbelDistanceSupport
import Bolza.SpectralTrace.AbelInversionBeta
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.IteratedDeriv.Within

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.EllipticOrbitalIdentity

open MeasureTheory Set
open AbelDistanceSupport AbelInversionBasic AbelInversionTest

theorem arg_derivative (x : ℝ) : HasDerivAt pointPairArg (2 * Real.sinh x) x :=
  ((Real.hasDerivAt_cosh x).sub_const 1).const_mul 2

theorem arg_image : pointPairArg '' Ioi 0 = Ioi 0 := by
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    change 0 < 2 * (Real.cosh x - 1)
    have h : 1 < Real.cosh x := Real.one_lt_cosh.mpr (mem_Ioi.mp hx).ne'
    linarith
  · intro hv
    have hv' : 1 < 1 + v / 2 := by linarith [mem_Ioi.mp hv]
    refine ⟨Real.arcosh (1 + v / 2), Real.arcosh_pos hv', ?_⟩
    rw [pointPairArg, Real.cosh_arcosh hv'.le]
    ring

theorem arg_injective : InjOn pointPairArg (Ioi 0) := by
  apply StrictMonoOn.injOn
  intro x hx y hy hxy
  have h : Real.cosh x < Real.cosh y := Real.cosh_lt_cosh.mpr (by
    rw [abs_of_pos (mem_Ioi.mp hx), abs_of_pos (mem_Ioi.mp hy)]
    exact hxy)
  unfold pointPairArg
  linarith

theorem arg_substitute (F : ℝ → ℝ) :
    (∫ v in Ioi (0 : ℝ), F v) =
      ∫ x in Ioi (0 : ℝ), (2 * Real.sinh x) * F (pointPairArg x) := by
  calc
    (∫ v in Ioi (0 : ℝ), F v) =
        ∫ x in Ioi (0 : ℝ), |2 * Real.sinh x| • F (pointPairArg x) := by
      conv_lhs => rw [← arg_image]
      exact integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun x _ => (arg_derivative x).hasDerivWithinAt) arg_injective F
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      change |2 * Real.sinh x| * F (pointPairArg x) = (2 * Real.sinh x) * F (pointPairArg x)
      rw [abs_of_pos (mul_pos zero_lt_two (Real.sinh_pos_iff.mpr (mem_Ioi.mp hx)))]

theorem sqrt_arg {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (pointPairArg x) = 2 * Real.sinh (x / 2) := by
  have h : pointPairArg x = (2 * Real.sinh (x / 2)) ^ 2 := by
    rw [pointPairArg, Real.cosh_eq_one_add_two_mul_sinh_half_sq]
    ring
  rw [h, Real.sqrt_sq (mul_nonneg zero_le_two (Real.sinh_nonneg_iff.mpr (by positivity)))]

private theorem derivative_testQ_arg {g : ℝ → ℝ} (he : g.Even) (hg : ContDiff ℝ 2 g)
    {x : ℝ} (hx : 0 < x) :
    (2 * Real.sinh x) * derivWithin (testQ g) (Ici 0) (pointPairArg x) = deriv g x := by
  have hp : pointPairArg x ∈ Ioi (0 : ℝ) := by
    rw [← arg_image]
    exact mem_image_of_mem _ hx
  have hq := (testQ_contDiffOn he hg).differentiableOn (by simp)
    (pointPairArg x) (mem_Ici.mpr hp.le)
  have hc := (hq.hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hp)).comp x (arg_derivative x)
  rw [show (testQ g ∘ pointPairArg) = g from funext (testQ_pointPairArg he)] at hc
  rw [hc.deriv, mul_comm]

private theorem identity_change_integrand {g : ℝ → ℝ} (he : g.Even) (hg : ContDiff ℝ 2 g)
    {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) :
    (2 * Real.sinh x) *
        (derivWithin (testQ g) (Ici 0) (pointPairArg x) / Real.sqrt (pointPairArg x)) =
      (1 / 2) * (deriv g x / Real.sinh (x / 2)) := by
  rw [← mul_div_assoc, derivative_testQ_arg he hg hx, sqrt_arg hx.le]
  field_simp [(Real.sinh_pos_iff.mpr (half_pos hx)).ne'] <;> ring

/-- The quotient has a continuous extension from the positive half-line. -/
theorem identity_integrand_extends {g : ℝ → ℝ} (he : g.Even) (hg : ContDiff ℝ 2 g) :
    ∃ F : ℝ → ℝ, ContinuousOn F (Ici 0) ∧
      ∀ x ∈ Ioi (0 : ℝ), F x = deriv g x / Real.sinh (x / 2) := by
  let F : ℝ → ℝ := fun x => 4 * Real.cosh (x / 2) *
    derivWithin (testQ g) (Ici 0) (pointPairArg x)
  refine ⟨F, ?_, ?_⟩
  · exact (show Continuous (fun x : ℝ => 4 * Real.cosh (x / 2)) by fun_prop).continuousOn.mul
      (((testQ_contDiffOn he hg).continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).comp
        (by unfold pointPairArg; fun_prop) (fun x _ => pointPairArg_nonneg x))
  · intro x hx
    dsimp [F]
    rw [← derivative_testQ_arg he hg hx]
    rw [show Real.sinh x = 2 * Real.sinh (x / 2) * Real.cosh (x / 2) by
      conv_lhs => rw [show x = x / 2 + x / 2 by ring, Real.sinh_add]
      ring]
    field_simp [(Real.sinh_pos_iff.mpr (half_pos hx)).ne'] <;> ring

theorem identity_integrand_integrable {g : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (he : g.Even) (hg : ContDiff ℝ 2 g) (hs : ∀ x, M < |x| → g x = 0) :
    IntegrableOn (fun x => deriv g x / Real.sinh (x / 2)) (Ioi 0) := by
  let F : ℝ → ℝ := fun v => derivWithin (testQ g) (Ici 0) v / Real.sqrt (v - 0)
  have hq := (testQ_contDiffOn he hg).continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  have hi : IntegrableOn F (Ioi 0) :=
    AbelInversionBeta.integrable_abel (M := pointPairArg M) hq
      (fun _ hv => TauCeti.derivWithin_eq_zero_of_lt (fun _ hw => testQ_eq_zero_of_lt hs hw)
        (Ici 0) hv)
      (show (0 : ℝ) ≤ 0 from le_rfl)
  rw [← arg_image] at hi
  have hj := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun x _ => (arg_derivative x).hasDerivWithinAt) arg_injective F).mp hi
  have hk : IntegrableOn (fun x => (2 : ℝ) • (|2 * Real.sinh x| • F (pointPairArg x))) (Ioi 0) :=
    by simpa only [IntegrableOn, smul_eq_mul] using hj.const_mul 2
  refine hk.congr_fun (fun x hx => ?_) measurableSet_Ioi
  simp only [smul_eq_mul, F, sub_zero, abs_of_pos (mul_pos zero_lt_two (Real.sinh_pos_iff.mpr hx))]
  rw [identity_change_integrand he hg hx]
  ring

/-- Identity value in Hejhal's point-pair normalization. -/
theorem identity_value {g : ℝ → ℝ} (he : g.Even) (hg : ContDiff ℝ 2 g) :
    distanceProfile g 0 =
      ((-(1 / (2 * Real.pi)) * ∫ x in Ioi (0 : ℝ), deriv g x / Real.sinh (x / 2) : ℝ) : ℂ) := by
  have harg : pointPairArg 0 = 0 := by simp [pointPairArg]
  rw [distanceProfile, harg, phi, abel]
  congr 1
  rw [arg_substitute]
  have hchange : (∫ x in Ioi (0 : ℝ), (2 * Real.sinh x) *
      (derivWithin (testQ g) (Ici 0) (pointPairArg x) / Real.sqrt (pointPairArg x - 0))) =
      ∫ x in Ioi (0 : ℝ), (1 / 2) * (deriv g x / Real.sinh (x / 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [sub_zero]
    exact identity_change_integrand he hg hx
  rw [hchange, integral_const_mul]
  field_simp [Real.pi_ne_zero] <;> ring

end Bolza.SpectralTrace.EllipticOrbitalIdentity
