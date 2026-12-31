/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYSchwarzianComposition
import Bolza.KYBall.KYSchwarzianUniqueness
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! The projective ambiguity of an odd, centered Schwarzian germ is a scale. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYSchwarzianOddGerm

open Filter Topology
open KYRatioSchwarzian (schwarzian logDerivative)

private theorem value_zero_of_odd {f : ℂ → ℂ}
    (h : (fun z => f (-z)) =ᶠ[𝓝 (0 : ℂ)] (fun z => -f z)) : f 0 = 0 := by
  have hv : f 0 = -f 0 := by simpa only [neg_zero] using h.self_of_nhds
  linear_combination hv / 2

private theorem second_zero_of_odd {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : (fun z => f (-z)) =ᶠ[𝓝 (0 : ℂ)] (fun z => -f z)) :
    deriv (deriv f) 0 = 0 := by
  have hNegAt (z : ℂ) : HasDerivAt (fun w : ℂ => -w) (-1) z :=
    (hasDerivAt_id z).neg
  have ht : Tendsto (fun z : ℂ => -z) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using (hNegAt 0).continuousAt.tendsto
  have hEven : (fun z => deriv f (-z)) =ᶠ[𝓝 (0 : ℂ)] deriv f := by
    filter_upwards [hf.eventually_analyticAt, ht.eventually hf.eventually_analyticAt,
      h.eventuallyEq_nhds] with z hz hzNeg hloc
    have hLeft : HasDerivAt (fun w => f (-w)) (deriv f (-z) * (-1)) z :=
      hzNeg.differentiableAt.hasDerivAt.comp z (hNegAt z)
    have hRight : HasDerivAt (fun w => -f w) (-deriv f z) z :=
      hz.differentiableAt.hasDerivAt.neg
    have he := hLeft.unique (hRight.congr_of_eventuallyEq hloc)
    exact neg_injective (by simpa only [mul_neg, mul_one] using he)
  have hEvenD : HasDerivAt (fun z => deriv f (-z)) (deriv (deriv f) 0 * (-1)) 0 := by
    have hd : HasDerivAt (deriv f) (deriv (deriv f) (-(0 : ℂ))) (-(0 : ℂ)) := by
      simpa only [neg_zero] using hf.deriv.differentiableAt.hasDerivAt
    have hFunction : deriv f ∘ (fun z : ℂ => -z) = (fun z => deriv f (-z)) := rfl
    have hAt : HasDerivAt (deriv f ∘ (fun z : ℂ => -z))
        (deriv (deriv f) (-(0 : ℂ)) * (-1)) 0 := hd.comp 0 (hNegAt 0)
    rw [hFunction, neg_zero] at hAt
    exact hAt
  have hEq := hEvenD.unique (hf.deriv.differentiableAt.hasDerivAt.congr_of_eventuallyEq hEven)
  linear_combination -hEq / 2

private theorem schwarzian_linear (a z : ℂ) : schwarzian (fun w => a * w) z = 0 := by
  have he : deriv (fun w : ℂ => a * w) = fun _ => a := by
    funext w
    have hd : HasDerivAt (fun w : ℂ => a * w) a w := by
      simpa only [one_mul, mul_one, id_eq] using (hasDerivAt_id w).const_mul a
    exact hd.deriv
  unfold schwarzian logDerivative
  simp only [he, deriv_const, zero_div, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_self]

/-- The two odd germs agree after multiplication by the ratio of their
first derivatives. This fixes the projective ambiguity without a separate
second-derivative normalization. -/
theorem eq_slope_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hf₁ : deriv f 0 ≠ 0) (hg₁ : deriv g 0 ≠ 0)
    (hfOdd : (fun z => f (-z)) =ᶠ[𝓝 (0 : ℂ)] fun z => -f z)
    (hgOdd : (fun z => g (-z)) =ᶠ[𝓝 (0 : ℂ)] fun z => -g z)
    (hSchwarz : schwarzian f =ᶠ[𝓝 (0 : ℂ)] schwarzian g) :
    f =ᶠ[𝓝 (0 : ℂ)] fun z => (deriv f 0 / deriv g 0) * g z := by
  let a := deriv f 0 / deriv g 0
  let L := fun w : ℂ => a * w
  let q := L ∘ g
  have hL (w : ℂ) : HasDerivAt L a w := by
    simpa only [L, id_eq, mul_one] using (hasDerivAt_id w).const_mul a
  have hLa (w : ℂ) : AnalyticAt ℂ L w := analyticAt_const.mul analyticAt_id
  have ha : a ≠ 0 := div_ne_zero hf₁ hg₁
  have hq : AnalyticAt ℂ q 0 := (hLa _).comp hg
  have hq₁ : deriv q 0 = deriv f 0 := by
    rw [show deriv q 0 = a * deriv g 0 from ((hL (g 0)).comp 0 hg.differentiableAt.hasDerivAt).deriv]
    exact div_mul_cancel₀ _ hg₁
  have hqOdd : (fun z => q (-z)) =ᶠ[𝓝 (0 : ℂ)] fun z => -q z := by
    filter_upwards [hgOdd] with z hz
    change a * g (-z) = -(a * g z)
    rw [hz, mul_neg]
  have hqSchwarz : schwarzian q =ᶠ[𝓝 (0 : ℂ)] schwarzian g := by
    filter_upwards [hg.eventually_analyticAt, hg.deriv.continuousAt.eventually_ne hg₁] with z hz hz₁
    have hL₁ : deriv L (g z) ≠ 0 := (hL (g z)).deriv.symm ▸ ha
    change schwarzian (L ∘ g) z = schwarzian g z
    rw [KYSchwarzianComposition.comp (hLa (g z)) hz hL₁ hz₁, schwarzian_linear a, zero_mul, zero_add]
  exact KYSchwarzianUniqueness.eq_of_same_schwarzian hf hq (hq₁.symm ▸ hf₁)
    (hSchwarz.trans hqSchwarz.symm) ((value_zero_of_odd hfOdd).trans (value_zero_of_odd hqOdd).symm)
    hq₁.symm ((second_zero_of_odd hf hfOdd).trans (second_zero_of_odd hq hqOdd).symm)

private theorem schwarzian_analytic {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (h₁ : deriv f z ≠ 0) : AnalyticAt ℂ (schwarzian f) z := by
  have hLog : AnalyticAt ℂ (logDerivative (deriv f)) z := hf.deriv.deriv.div hf.deriv h₁
  exact hLog.deriv.sub ((hLog.pow 2).div analyticAt_const (by norm_num))

/-- Equality of the Schwarzians on any set accumulating at the center
suffices. In particular, the ordinary slit formulas may be compared on
interior points while the normalization is imposed at the ramified center. -/
theorem eq_slope_mul_of_frequently {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hf₁ : deriv f 0 ≠ 0) (hg₁ : deriv g 0 ≠ 0)
    (hfOdd : (fun z => f (-z)) =ᶠ[𝓝 (0 : ℂ)] fun z => -f z)
    (hgOdd : (fun z => g (-z)) =ᶠ[𝓝 (0 : ℂ)] fun z => -g z)
    (hSchwarz : ∃ᶠ z in 𝓝[≠] (0 : ℂ), schwarzian f z = schwarzian g z) :
    f =ᶠ[𝓝 (0 : ℂ)] fun z => (deriv f 0 / deriv g 0) * g z := by
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp
    ((schwarzian_analytic hf hf₁).eventually_analyticAt.and
      (schwarzian_analytic hg hg₁).eventually_analyticAt)
  have hfa : AnalyticOnNhd ℂ (schwarzian f) (Metric.ball 0 r) := fun z hz => (hBall hz).1
  have hga : AnalyticOnNhd ℂ (schwarzian g) (Metric.ball 0 r) := fun z hz => (hBall hz).2
  have he := hfa.eqOn_of_preconnected_of_frequently_eq hga
    (convex_ball (0 : ℂ) r).isPreconnected (Metric.mem_ball_self hr) hSchwarz
  exact eq_slope_mul hf hg hf₁ hg₁ hfOdd hgOdd ((show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ Metric.ball 0 r from Metric.ball_mem_nhds 0 hr).mono he)

end Bolza.KYBall.KYSchwarzianOddGerm

#print axioms Bolza.KYBall.KYSchwarzianOddGerm.eq_slope_mul
#print axioms Bolza.KYBall.KYSchwarzianOddGerm.eq_slope_mul_of_frequently
