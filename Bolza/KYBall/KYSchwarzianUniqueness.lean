/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYRatioSchwarzian

/-! The Schwarzian determines a regular analytic germ after its value
and first two derivatives have been fixed. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYSchwarzianUniqueness

open Filter Topology
open KYRatioSchwarzian (logDerivative schwarzian)

private theorem eq_const_near {f : ℂ → ℂ} {z : ℂ}
    (h : ∀ᶠ x in 𝓝 z, HasDerivAt f 0 x) : f =ᶠ[𝓝 z] fun _ => f z := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds z hr] with x hx
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z r).isPreconnected
    (fun w hw => (hball hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hball hw).deriv) hx (Metric.mem_ball_self hr)

private theorem same_logDerivative {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (hf₁ : deriv f z ≠ 0) (hg₁ : deriv g z ≠ 0)
    (hSchwarz : schwarzian f =ᶠ[𝓝 z] schwarzian g)
    (hAt : logDerivative (deriv f) z = logDerivative (deriv g) z) :
    logDerivative (deriv f) =ᶠ[𝓝 z] logDerivative (deriv g) := by
  let A := logDerivative (deriv f)
  let B := logDerivative (deriv g)
  let D := fun x => A x - B x
  let P := fun x => deriv f x * deriv g x
  let R := fun x => D x ^ 2 / P x
  have hNonzeroF := hf.deriv.continuousAt.eventually_ne hf₁
  have hNonzeroG := hg.deriv.continuousAt.eventually_ne hg₁
  have hR : ∀ᶠ x in 𝓝 z, HasDerivAt R 0 x := by
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt,
      hNonzeroF, hNonzeroG, hSchwarz] with x hfx hgx hf₀ hg₀ hEq
    have hDiffA : HasDerivAt A (deriv A x) x :=
      ((hfx.deriv.deriv.div hfx.deriv hf₀).differentiableAt : DifferentiableAt ℂ A x).hasDerivAt
    have hDiffB : HasDerivAt B (deriv B x) x :=
      ((hgx.deriv.deriv.div hgx.deriv hg₀).differentiableAt : DifferentiableAt ℂ B x).hasDerivAt
    have hDEq : deriv A x - deriv B x = D x * (A x + B x) / 2 := by
      change deriv A x - A x ^ 2 / 2 = deriv B x - B x ^ 2 / 2 at hEq
      dsimp only [D]
      linear_combination hEq
    have hD : HasDerivAt D (D x * (A x + B x) / 2) x := hDEq ▸ hDiffA.sub hDiffB
    have hP : HasDerivAt P ((A x + B x) * P x) x := by
      convert hfx.deriv.differentiableAt.hasDerivAt.mul hgx.deriv.differentiableAt.hasDerivAt using 1
      dsimp only [A, B, P, logDerivative]
      field_simp [hf₀, hg₀] <;> ring
    have hPn : P x ≠ 0 := mul_ne_zero hf₀ hg₀
    have hD₂ : HasDerivAt (fun w => D w ^ 2) (D x ^ 2 * (A x + B x)) x := by
      convert hD.pow 2 using 1
      norm_num <;> ring
    have hQ := hD₂.div hP hPn
    have hCancel : (D x ^ 2 * (A x + B x) * P x - D x ^ 2 * ((A x + B x) * P x)) /
        P x ^ 2 = 0 := by ring
    exact hCancel ▸ hQ
  have hRz : R z = 0 := by
    change (logDerivative (deriv f) z - logDerivative (deriv g) z) ^ 2 / P z = 0
    rw [hAt, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div]
  filter_upwards [eq_const_near hR, hNonzeroF, hNonzeroG] with x hx hf₀ hg₀
  change D x ^ 2 / P x = R z at hx
  rw [hRz] at hx
  have hD : D x ^ 2 = 0 := (div_eq_zero_iff.mp hx).resolve_right (mul_ne_zero hf₀ hg₀)
  rw [pow_two] at hD
  exact sub_eq_zero.mp ((mul_eq_zero.mp hD).elim id id)

/-- The three initial values fix the local projective ambiguity of
the Schwarzian on an unramified coordinate. -/
theorem eq_of_same_schwarzian {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) (h₁ : deriv g z ≠ 0)
    (hSchwarz : schwarzian f =ᶠ[𝓝 z] schwarzian g)
    (hValue : f z = g z) (hSlope : deriv f z = deriv g z)
    (hSecond : deriv (deriv f) z = deriv (deriv g) z) :
    f =ᶠ[𝓝 z] g := by
  let Q := fun x => deriv f x / deriv g x
  have hf₁ : deriv f z ≠ 0 := by rw [hSlope]; exact h₁
  have hAt : logDerivative (deriv f) z = logDerivative (deriv g) z := by
    simp only [logDerivative, hSlope, hSecond]
  have hLog := same_logDerivative hf hg hf₁ h₁ hSchwarz hAt
  have hQ : ∀ᶠ x in 𝓝 z, HasDerivAt Q 0 x := by
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt,
      hf.deriv.continuousAt.eventually_ne hf₁, hg.deriv.continuousAt.eventually_ne h₁,
      hLog] with x hfx hgx hf₀ hg₀ hEq
    have hCross : deriv (deriv f) x * deriv g x - deriv f x * deriv (deriv g) x = 0 := by
      change deriv (deriv f) x / deriv f x = deriv (deriv g) x / deriv g x at hEq
      have h := (div_eq_div_iff hf₀ hg₀).mp hEq
      exact sub_eq_zero.mpr (h.trans (mul_comm _ _))
    have h := hfx.deriv.differentiableAt.hasDerivAt.div hgx.deriv.differentiableAt.hasDerivAt hg₀
    change HasDerivAt (deriv f / deriv g) 0 x
    simpa only [hCross, zero_div] using h
  have hD : ∀ᶠ x in 𝓝 z, HasDerivAt (fun w => f w - g w) 0 x := by
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt,
      hg.deriv.continuousAt.eventually_ne h₁, eq_const_near hQ] with x hfx hgx hg₀ hx
    change deriv f x / deriv g x = Q z at hx
    have hQz : Q z = 1 := by dsimp only [Q]; rw [hSlope, div_self h₁]
    rw [hQz] at hx
    have hd := (div_eq_iff hg₀).mp hx
    change HasDerivAt (f - g) 0 x
    simpa only [one_mul, hd, sub_self] using
      hfx.differentiableAt.hasDerivAt.sub hgx.differentiableAt.hasDerivAt
  filter_upwards [eq_const_near hD] with x hx
  change f x - g x = f z - g z at hx
  rw [hValue, sub_self] at hx
  exact sub_eq_zero.mp hx

end Bolza.KYBall.KYSchwarzianUniqueness

#print axioms Bolza.KYBall.KYSchwarzianUniqueness.eq_of_same_schwarzian
