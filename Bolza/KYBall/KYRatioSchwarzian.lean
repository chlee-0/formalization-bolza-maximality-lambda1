/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.NativeChamberSchwarzGaussBasis

/-! Recover the Schwarzian from the two solutions of the normalized
coarse octagon equation. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYRatioSchwarzian

open Filter Topology
open NativeChamberSchwarzGaussBasis (wronskian)

def logDerivative (f : ℂ → ℂ) (z : ℂ) : ℂ := deriv f z / f z

def schwarzian (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (logDerivative (deriv f)) z - (logDerivative (deriv f) z) ^ 2 / 2

/-- The Schwarzian of the ratio of two local solutions depends only on
the coefficients of their common differential equation. -/
theorem ratio (f g P Q : ℂ → ℂ) {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) (hP : AnalyticAt ℂ P z)
    (hf₀ : f z ≠ 0) (hW₀ : wronskian f g z ≠ 0)
    (hF : ∀ᶠ x in 𝓝 z, deriv (deriv f) x + P x * deriv f x + Q x * f x = 0)
    (hG : ∀ᶠ x in 𝓝 z, deriv (deriv g) x + P x * deriv g x + Q x * g x = 0) :
    schwarzian (fun x => g x / f x) z = 2 * Q z - deriv P z - P z ^ 2 / 2 := by
  let W := wronskian f g
  let F : ℂ → ℂ := fun x => g x / f x
  have hDv (x : ℂ) (hfx : AnalyticAt ℂ f x) (hgx : AnalyticAt ℂ g x) (hx : f x ≠ 0) :
      deriv F x = W x / f x ^ 2 := by
    change deriv (g / f) x = _
    rw [(hgx.differentiableAt.hasDerivAt.div hfx.differentiableAt.hasDerivAt hx).deriv]
    unfold W wronskian
    ring
  have hNear : deriv F =ᶠ[𝓝 z] fun x => W x / f x ^ 2 := by
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt,
      hf.continuousAt.eventually_ne hf₀] with x hfx hgx hx
    exact hDv x hfx hgx hx
  have hW (x : ℂ) (hfx : AnalyticAt ℂ f x) (hgx : AnalyticAt ℂ g x)
      (heF : deriv (deriv f) x + P x * deriv f x + Q x * f x = 0)
      (heG : deriv (deriv g) x + P x * deriv g x + Q x * g x = 0) :
      HasDerivAt W (-(P x) * W x) x := by
    have hD := (hfx.differentiableAt.hasDerivAt.mul hgx.deriv.differentiableAt.hasDerivAt).sub
      (hfx.deriv.differentiableAt.hasDerivAt.mul hgx.differentiableAt.hasDerivAt)
    change HasDerivAt W (deriv f x * deriv g x + f x * deriv (deriv g) x -
      (deriv (deriv f) x * g x + deriv f x * deriv g x)) x at hD
    have he : deriv f x * deriv g x + f x * deriv (deriv g) x -
        (deriv (deriv f) x * g x + deriv f x * deriv g x) = -(P x) * W x := by
      unfold W wronskian
      linear_combination f x * heG - g x * heF
    rw [he] at hD
    exact hD
  have hWc : ContinuousAt W z :=
    ((hf.mul hg.deriv).sub (hf.deriv.mul hg)).continuousAt
  have hR : logDerivative (deriv F) =ᶠ[𝓝 z] fun x => -P x - 2 * logDerivative f x := by
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt,
      hf.continuousAt.eventually_ne hf₀, hWc.eventually_ne hW₀,
      hF, hG, hNear.eventuallyEq_nhds] with x hfx hgx hfx₀ hWx₀ heF heG hx
    have hD := ((hW x hfx hgx heF heG).div (hfx.differentiableAt.hasDerivAt.pow 2)
      (pow_ne_zero 2 hfx₀)).congr_of_eventuallyEq hx
    unfold logDerivative
    rw [hD.deriv, hDv x hfx hgx hfx₀]
    simp only [Pi.pow_apply, Nat.cast_ofNat, show 2 - 1 = 1 by decide, pow_one]
    field_simp [hfx₀, hWx₀]
  have hLog := hf.deriv.differentiableAt.hasDerivAt.div hf.differentiableAt.hasDerivAt hf₀
  have hR' := ((hP.differentiableAt.hasDerivAt.neg).sub
    (hLog.const_mul 2)).congr_of_eventuallyEq hR
  change schwarzian F z = _
  unfold schwarzian
  rw [hR'.deriv, hR.self_of_nhds]
  have he : deriv (deriv f) z + P z * deriv f z + Q z * f z = 0 := hF.self_of_nhds
  calc
    _ = 2 * Q z - deriv P z - P z ^ 2 / 2 -
        2 * (deriv (deriv f) z + P z * deriv f z + Q z * f z) / f z := by
      unfold logDerivative
      field_simp [hf₀]
      ring
    _ = _ := by rw [he, mul_zero, zero_div, sub_zero]

theorem coarse_normal_form {z : ℂ} (hz : z ≠ 0) (h₁ : 1 - z ≠ 0) :
    2 * (3 / (16 * z * (1 - z) ^ 2)) - (-(7 / 8) / z ^ 2) -
      ((7 / 8) / z) ^ 2 / 2 = (63 / 128 : ℂ) / z ^ 2 + 3 / (8 * z * (1 - z) ^ 2) := by
  field_simp [hz, h₁]
  ring

end Bolza.KYBall.KYRatioSchwarzian

#print axioms Bolza.KYBall.KYRatioSchwarzian.ratio
#print axioms Bolza.KYBall.KYRatioSchwarzian.coarse_normal_form
