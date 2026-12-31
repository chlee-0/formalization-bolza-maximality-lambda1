/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EllipticOrbitalFubini
import Bolza.SpectralTrace.EllipticOrbitalIdentity
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.WeylFractionalIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.IteratedDeriv.Within

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.EllipticOrbitalAbel

open MeasureTheory Set
open AbelInversionBasic AbelInversionTest AbelInversionPrimitive
open EllipticOrbitalIdentity EllipticOrbitalPrimitive EllipticOrbitalFubini

private theorem derivative_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (derivative a) volume 0 b := by
  have h : IntervalIntegrable (fun v : ℝ => v ^ (-(1 / 2) : ℝ)) volume 0 b :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hc : ContinuousOn (fun v => Real.sqrt a / (v + a)) (Icc 0 b) :=
    continuousOn_const.div (continuous_id.add_const a).continuousOn
      (fun v hv => (add_pos_of_nonneg_of_pos hv.1 ha).ne')
  have hu : ContinuousOn (fun v => Real.sqrt a / (v + a)) (uIcc 0 b) := by
    rwa [uIcc_of_le hb.le]
  have hm := h.mul_continuousOn hu
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le] at hm ⊢
  refine hm.congr_fun (fun v hv => ?_) measurableSet_Ioc
  change v ^ (-(1 / 2) : ℝ) * (Real.sqrt a / (v + a)) = derivative a v
  rw [Real.rpow_neg hv.1.le, ← Real.sqrt_eq_rpow, derivative]
  simp only [div_eq_mul_inv]
  ring

private theorem cutoff_integral {f : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ v, b < v → f v = 0) :
    (∫ v in Ioi (0 : ℝ), f v) = ∫ v in 0..b, f v := by
  rw [intervalIntegral.integral_of_le hb]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Ioc_subset_Ioi_self (fun v hv => hf v (lt_of_not_ge (fun h => hv.2 ⟨hv.1, h⟩)))

private theorem parts {Q : ℝ → ℝ} {B a : ℝ} (ha : 0 < a)
    (hQ : ContDiffOn ℝ 1 Q (Ici 0)) (hs : ∀ v, B < v → Q v = 0) :
    (∫ v in Ioi (0 : ℝ), Q v * derivative a v) =
      -(∫ v in Ioi (0 : ℝ), derivWithin Q (Ici 0) v * primitive a v) := by
  let b := max B 0 + 1
  have hb : 0 < b := by dsimp [b]; linarith [le_max_right B 0]
  have hB : B < b := by dsimp [b]; linarith [le_max_left B 0]
  have hsub : Icc 0 b ⊆ Ici (0 : ℝ) := fun _ hx => hx.1
  have hc := (hQ.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono hsub
  have hq : ∀ v ∈ Ioo (min 0 b) (max 0 b), HasDerivAt Q (derivWithin Q (Ici 0) v) v := by
    intro v hv
    rw [min_eq_left hb.le, max_eq_right hb.le] at hv
    exact ((hQ.differentiableOn (by simp) v hv.1.le).hasDerivWithinAt).hasDerivAt (Ici_mem_nhds hv.1)
  have hp : ∀ v ∈ Ioo (min 0 b) (max 0 b), HasDerivAt (primitive a) (derivative a v) v := by
    intro v hv
    rw [min_eq_left hb.le, max_eq_right hb.le] at hv
    exact primitive_derivative ha hv.1
  rw [cutoff_integral (f := fun v => Q v * derivative a v) hb.le
      (fun v hv => by rw [hs v (hB.trans hv), zero_mul]),
    cutoff_integral (f := fun v => derivWithin Q (Ici 0) v * primitive a v) hb.le
      (fun v hv => by rw [TauCeti.derivWithin_eq_zero_of_lt hs (Ici 0) (hB.trans hv), zero_mul]),
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (by rw [uIcc_of_le hb.le]; exact hQ.continuousOn.mono hsub)
      (primitive_continuous a).continuousOn
      hq hp (hc.intervalIntegrable_of_Icc hb.le) (derivative_integrable ha hb)]
  simp [hs b hB, primitive]

theorem phi_continuousOn {Q : ℝ → ℝ} {B : ℝ} (hQ : ContDiffOn ℝ 1 Q (Ici 0))
    (hs : ∀ v, B < v → Q v = 0) : ContinuousOn (phi Q) (Ici 0) := by
  have hW := TauCeti.continuousOn_weylFractionalIntegral (a := 1 / 2) (by norm_num)
    (hQ.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl)
    (fun _ hv => TauCeti.derivWithin_eq_zero_of_lt hs (Ici 0) hv)
  exact ((((continuousOn_const (c := Real.sqrt Real.pi)).mul hW).neg).div_const Real.pi).congr (fun v _ => by
    rw [phi, AbelInversionBeta.abel_eq_sqrt_pi_mul_weyl] <;> rfl)

private theorem evaluate_abel {Q : ℝ → ℝ} {a B : ℝ} (ha : 0 < a)
    (hQ : ContDiffOn ℝ 1 Q (Ici 0)) (hs : ∀ v, B < v → Q v = 0) :
    (Real.pi / Real.sqrt a) * (∫ w in Ioi (0 : ℝ), phi Q w / Real.sqrt (w + a)) =
      (∫ v in Ioi (0 : ℝ), Q v * derivative a v) / Real.sqrt a := by
  let q := derivWithin Q (Ici 0)
  have hh : (∫ w in Ioi (0 : ℝ), phi Q w / Real.sqrt (w + a)) =
      (-Real.pi⁻¹) * (∫ w in Ioi (0 : ℝ), abel q w / Real.sqrt (w + a)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
    change phi Q w / Real.sqrt (w + a) = (-Real.pi⁻¹) * (abel q w / Real.sqrt (w + a))
    unfold phi q
    simp only [div_eq_mul_inv] <;> ring
  rw [hh, swap_abel ha (hQ.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl)
    (fun _ hv => TauCeti.derivWithin_eq_zero_of_lt hs (Ici 0) hv), parts ha hQ hs]
  field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr ha).ne'] <;> ring

private theorem final_weight {g : ℝ → ℝ} (he : g.Even) {α x : ℝ} (hα : α < 1)
    (hx : 0 < x) :
    (2 * Real.sinh x) *
      (testQ g (pointPairArg x) * derivative (2 * (1 - α)) (pointPairArg x) /
        Real.sqrt (2 * (1 - α))) =
    g x * (Real.cosh (x / 2) / (Real.cosh x - α)) := by
  have hs : Real.sinh x = 2 * Real.sinh (x / 2) * Real.cosh (x / 2) := by
    conv_lhs => rw [show x = x / 2 + x / 2 by ring, Real.sinh_add]
    ring
  rw [testQ_pointPairArg he, derivative, sqrt_arg hx.le, hs, pointPairArg]
  have hd : 0 < Real.cosh x - α := sub_pos.mpr (hα.trans_le (Real.one_le_cosh x))
  field_simp [(Real.sinh_pos_iff.mpr (half_pos hx)).ne',
    (Real.sqrt_pos.mpr (by linarith : 0 < 2 * (1 - α))).ne', hd.ne',
    (show 2 * (Real.cosh x - 1) + 2 * (1 - α) ≠ 0 by linarith)] <;> ring

theorem elliptic_abel {g : ℝ → ℝ} {M α : ℝ} (hα : α < 1)
    (he : g.Even) (hg : ContDiff ℝ 2 g) (hs : ∀ x, M < |x| → g x = 0) :
    (Real.pi / Real.sqrt (2 * (1 - α))) *
        (∫ w in Ioi (0 : ℝ), phi (testQ g) w / Real.sqrt (w + 2 * (1 - α))) =
      ∫ x in Ioi (0 : ℝ), g x * (Real.cosh (x / 2) / (Real.cosh x - α)) := by
  have ha : 0 < 2 * (1 - α) := by linarith
  have hS : ∀ v, pointPairArg M < v → testQ g v = 0 := fun _ h => testQ_eq_zero_of_lt hs h
  rw [evaluate_abel ha (testQ_contDiffOn he hg) hS, ← integral_div, arg_substitute]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hx => final_weight he hα hx

end Bolza.SpectralTrace.EllipticOrbitalAbel
