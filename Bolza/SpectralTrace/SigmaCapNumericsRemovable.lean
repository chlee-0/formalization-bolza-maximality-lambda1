/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.SigmaCapNumericsSmooth
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

namespace Bolza.SpectralTrace.SigmaCapNumericsRemovable

open Set Filter MeasureTheory
open scoped Topology
open SigmaCapNumericsSpline SigmaCapNumericsSmooth

private theorem deriv_spline_zero : deriv spline 0 = 0 := by
  rw [deriv_spline_core le_rfl (by norm_num)]
  ring

private theorem tendsto_div_at_zero {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hb : b ≠ 0) :
    Tendsto (fun x => f x / g x) (𝓝[≠] 0) (𝓝 (a / b)) := by
  have h := hf.tendsto_slope.div hg.tendsto_slope hb
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hn : x ≠ 0 := by simpa using hx
  change slope f 0 x / slope g 0 x = f x / g x
  simpa only [slope_def_field, hf0, hg0, sub_zero] using
    div_div_div_cancel_right₀ hn (f x) (g x)

private theorem deriv_spline_div_integrable {g : ℝ → ℝ} {b : ℝ}
    (hg : Continuous g) (hg' : HasDerivAt g b 0) (hg0 : g 0 = 0) (hb : b ≠ 0)
    (hgn : ∀ x ≠ 0, g x ≠ 0) :
    ∃ F : ℝ → ℝ, Continuous F ∧ Integrable F volume ∧
      EqOn F (fun x => deriv spline x / g x) ({0}ᶜ : Set ℝ) := by
  let f := deriv spline
  have hc : Continuous f := spline_contDiff.continuous_deriv (by norm_num)
  have hd : HasDerivAt f (deriv f 0) 0 :=
    (spline_contDiff.differentiable_deriv_two 0).hasDerivAt
  let F := Function.update (fun x => f x / g x) 0 (deriv f 0 / b)
  have hEq : EqOn F (fun x => f x / g x) ({0}ᶜ : Set ℝ) := by
    intro x hx
    exact Function.update_of_ne (by simpa using hx) _ _
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      exact continuousAt_update_same.mpr (tendsto_div_at_zero hd hg' deriv_spline_zero hg0 hb)
    · refine (hc.continuousAt.div hg.continuousAt (hgn x hx)).congr ?_
      filter_upwards [eventually_ne_nhds hx] with y hy
      exact (hEq (by simpa using hy)).symm
  refine ⟨F, hF, ?_, hEq⟩
  apply hF.integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(6 / 5 : ℝ)) (b := 6 / 5)) ?_
  intro x hx
  by_contra hn
  have h : (6 / 5 : ℝ) < |x| := lt_of_not_ge fun h => hn (abs_le.mp h)
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at h
  change F x ≠ 0 at hx
  apply hx
  rw [hEq (by simpa using hx0)]
  change deriv spline x / g x = 0
  rw [deriv_spline_eq_zero h, zero_div]

private theorem restrict_extension {f : ℝ → ℝ}
    (h : ∃ F : ℝ → ℝ, Continuous F ∧ Integrable F volume ∧ EqOn F f ({0}ᶜ : Set ℝ)) :
    ∃ F : ℝ → ℝ, Continuous F ∧ IntegrableOn f (Ioi 0) volume ∧ EqOn F f (Ioi 0) := by
  obtain ⟨F, hc, hi, he⟩ := h
  have he' : EqOn F f (Ioi 0) := by
    intro x hx
    exact he (by simpa using (mem_Ioi.mp hx).ne')
  exact ⟨F, hc, (integrableOn_congr_fun he' measurableSet_Ioi).mp hi.integrableOn, he'⟩

private theorem sinh_half_extension :
    ∃ F : ℝ → ℝ, Continuous F ∧ IntegrableOn (fun x => deriv spline x / Real.sinh (x / 2)) (Ioi 0) ∧
      EqOn F (fun x => deriv spline x / Real.sinh (x / 2)) (Ioi 0) := by
  apply restrict_extension
  have hd : HasDerivAt (fun x : ℝ => Real.sinh (x / 2)) (1 / 2) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).div_const 2).sinh
  apply deriv_spline_div_integrable (by fun_prop) hd (by simp) (by norm_num)
  intro x hx
  exact Real.sinh_ne_zero.mpr (div_ne_zero hx (by norm_num))

theorem identity_integrand_continuous_extension :
    ∃ F : ℝ → ℝ, Continuous F ∧ EqOn F (fun x => deriv spline x / Real.sinh (x / 2)) (Ioi 0) := by
  obtain ⟨F, hc, _, he⟩ := sinh_half_extension
  exact ⟨F, hc, he⟩

theorem identity_integrable : IntegrableOn (fun x => deriv spline x / Real.sinh (x / 2)) (Ioi 0) :=
  let ⟨_, _, hi, _⟩ := sinh_half_extension
  hi

theorem comparison_integrable : IntegrableOn (fun x => -deriv spline x / x) (Ioi 0) := by
  have h := restrict_extension
    (deriv_spline_div_integrable continuous_id (hasDerivAt_id' 0) rfl one_ne_zero (fun _ h => h))
  obtain ⟨_, _, hi, _⟩ := h
  refine hi.neg.congr_fun ?_ measurableSet_Ioi
  intro x _
  change -(deriv spline x / x) = -deriv spline x / x
  rw [neg_div]

end Bolza.SpectralTrace.SigmaCapNumericsRemovable
