/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.AbelInversion
import TauCeti.Analysis.Calculus.IteratedDeriv.Within
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Abel injectivity on the closed nonnegative half-line. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.ConvolutionLineTestInjective

open MeasureTheory Set Filter
open scoped Topology
open AbelInversionBasic (abel phi)
open AbelInversionBeta (abel_twice abel_eq_sqrt_pi_mul_weyl)

theorem pointPairArg_surjective {u : ℝ} (hu : 0 ≤ u) :
    AbelInversionTest.pointPairArg (Real.arcosh (1+u/2)) = u := by
  rw [AbelInversionTest.pointPairArg, Real.cosh_arcosh (by linarith)]
  ring

private theorem integrable_tail {f : ℝ → ℝ} {M u : ℝ} (hf : ContinuousOn f (Ici 0))
    (hM : ∀ v, M < v → f v = 0) (hu : 0 ≤ u) : IntegrableOn f (Ioi u) := by
  let b := max u M
  have hub : u ≤ b := le_max_left _ _
  have hsub : Icc u b ⊆ Ici (0 : ℝ) := fun _ hv => hu.trans hv.1
  have hIcc : IntegrableOn f (Icc u b) := (hf.mono hsub).integrableOn_compact isCompact_Icc
  have hfin : IntegrableOn f (Ioc u b) := hIcc.mono_set Ioc_subset_Icc_self
  have hzero : IntegrableOn f (Ioi b) :=
    (integrableOn_congr_fun (s := Ioi b)
      (fun v hv => hM v ((le_max_right u M).trans_lt hv)) measurableSet_Ioi).2
      (by simp)
  rw [← Ioc_union_Ioi_eq_Ioi hub]
  exact hfin.union hzero

private theorem eq_of_tail_eq {f g : ℝ → ℝ} {M N : ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hfM : ∀ v, M < v → f v = 0) (hgN : ∀ v, N < v → g v = 0)
    (htail : ∀ v, 0 ≤ v → (∫ w in Ioi v, f w) = ∫ w in Ioi v, g w)
    {u : ℝ} (hu : 0 ≤ u) : f u = g u := by
  let F : ℝ → ℝ := fun x => f (max x 0) - g (max x 0)
  have hc : Continuous F :=
    ((hf.sub hg).comp_continuous (continuous_id.max continuous_const)
      (fun x => le_max_right x 0))
  let P : ℝ → ℝ := fun v => ∫ x in 0..v, F x
  have hP (v : ℝ) (hv : 0 ≤ v) : P v = 0 := by
    have h1 := integrable_tail hf hfM (u := 0) le_rfl
    have h2 := integrable_tail hg hgN (u := 0) le_rfl
    have hF : (∫ x in 0..v, F x) = ∫ x in 0..v, f x - g x := by
      rw [intervalIntegral.integral_of_le hv, intervalIntegral.integral_of_le hv]
      exact setIntegral_congr_fun measurableSet_Ioc fun x hx => by
        simp only [F, max_eq_left hx.1.le]
    rw [show P v = _ from hF, intervalIntegral.integral_sub
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hv |>.mpr
        (h1.mono_set fun _ hx => hx.1))
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hv |>.mpr
        (h2.mono_set fun _ hx => hx.1)),
      ← intervalIntegral.integral_Ioi_sub_Ioi h1 hv,
      ← intervalIntegral.integral_Ioi_sub_Ioi h2 hv, htail 0 le_rfl, htail v hv, sub_self]
  have hd : HasDerivAt P (F u) u := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable _ _) hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hz : HasDerivWithinAt P 0 (Ici 0) u :=
    (hasDerivWithinAt_const u (Ici 0) (0 : ℝ)).congr_of_eventuallyEq_of_mem
      ((eventually_mem_nhdsWithin).mono fun v hv => hP v hv) hu
  have he : F u = 0 := (hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 u hu)).symm.trans
    (hz.derivWithin (uniqueDiffOn_Ici 0 u hu))
  exact sub_eq_zero.mp (by simpa only [F, max_eq_left hu] using he)

theorem abel_inj {f g : ℝ → ℝ} {M N : ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hfM : ∀ v, M < v → f v = 0) (hgN : ∀ v, N < v → g v = 0)
    (h : EqOn (abel f) (abel g) (Ici 0)) : EqOn f g (Ici 0) := by
  intro u hu
  apply eq_of_tail_eq hf hg hfM hgN _ hu
  intro v hv
  have he : abel (abel f) v = abel (abel g) v := by
    unfold abel
    exact setIntegral_congr_fun measurableSet_Ioi fun w hw =>
      congrArg (· / Real.sqrt (w-v)) (h (hv.trans (mem_Ioi.mp hw).le))
  rw [abel_twice hf hfM hv, abel_twice hg hgN hv] at he
  exact mul_left_cancel₀ Real.pi_ne_zero he

theorem continuousOn_phi {Q : ℝ → ℝ} {M : ℝ}
    (hQ : ContDiffOn ℝ 1 Q (Ici 0)) (hM : ∀ v, M < v → Q v = 0) :
    ContinuousOn (phi Q) (Ici 0) := by
  have hd := hQ.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  have hcut : ∀ v, M < v → derivWithin Q (Ici 0) v = 0 :=
    fun v hv => TauCeti.derivWithin_eq_zero_of_lt hM (Ici 0) hv
  have hW := TauCeti.continuousOn_weylFractionalIntegral (a := 1 / 2) (by norm_num) hd hcut
  have hAbel : ContinuousOn (abel (derivWithin Q (Ici 0))) (Ici 0) :=
    (continuousOn_const.mul hW).congr fun w _ => abel_eq_sqrt_pi_mul_weyl _ _
  exact hAbel.neg.div_const _

end Bolza.SpectralTrace.ConvolutionLineTestInjective
