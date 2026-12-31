/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYRatioSchwarzian

/-! The change-of-coordinate law for the Schwarzian of the inverse branch. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYSchwarzianComposition

open Filter Topology
open KYRatioSchwarzian (logDerivative schwarzian)

private theorem logSlope_comp {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f (g z)) (hg : AnalyticAt ℂ g z)
    (hdf : deriv f (g z) ≠ 0) (hdg : deriv g z ≠ 0) :
    logDerivative (deriv (f ∘ g)) =ᶠ[𝓝 z]
      fun w => logDerivative (deriv f) (g w) * deriv g w + logDerivative (deriv g) w := by
  have hfa : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ f (g w) :=
    hg.continuousAt.eventually hf.eventually_analyticAt
  have hfd : ∀ᶠ w in 𝓝 z, deriv f (g w) ≠ 0 :=
    hg.continuousAt.eventually (hf.deriv.continuousAt.eventually_ne hdf)
  have hcomp : deriv (f ∘ g) =ᶠ[𝓝 z] fun w => deriv f (g w) * deriv g w := by
    filter_upwards [hfa, hg.eventually_analyticAt] with w hfw hgw
    exact (hfw.differentiableAt.hasDerivAt.comp w hgw.differentiableAt.hasDerivAt).deriv
  filter_upwards [hfa, hg.eventually_analyticAt, hfd, hg.deriv.continuousAt.eventually_ne hdg,
    hcomp.eventuallyEq_nhds] with w hfw hgw hdfw hdgw hw
  have hd := ((hfw.deriv.differentiableAt.hasDerivAt.comp w hgw.differentiableAt.hasDerivAt).mul
    hgw.deriv.differentiableAt.hasDerivAt).congr_of_eventuallyEq hw
  unfold logDerivative
  rw [hd.deriv, hw.self_of_nhds]
  simp only [Function.comp_apply]
  field_simp [hdfw, hdgw] <;> ring

/-- Change the regular coordinate in the inverse Schwarzian equation. -/
theorem comp {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f (g z)) (hg : AnalyticAt ℂ g z)
    (hdf : deriv f (g z) ≠ 0) (hdg : deriv g z ≠ 0) :
    schwarzian (f ∘ g) z = schwarzian f (g z) * deriv g z ^ 2 + schwarzian g z := by
  let F := logDerivative (deriv f)
  let G := logDerivative (deriv g)
  have hF : AnalyticAt ℂ F (g z) := hf.deriv.deriv.div hf.deriv hdf
  have hG : AnalyticAt ℂ G z := hg.deriv.deriv.div hg.deriv hdg
  have hNear := logSlope_comp hf hg hdf hdg
  have hProduct := (hF.differentiableAt.hasDerivAt.comp z hg.differentiableAt.hasDerivAt).mul
    hg.deriv.differentiableAt.hasDerivAt
  have hd := (hProduct.add hG.differentiableAt.hasDerivAt).congr_of_eventuallyEq hNear
  unfold schwarzian
  rw [hd.deriv, hNear.self_of_nhds]
  change (deriv F (g z) * deriv g z * deriv g z + F (g z) * deriv (deriv g) z +
      deriv G z) - (F (g z) * deriv g z + G z) ^ 2 / 2 =
    (deriv F (g z) - F (g z) ^ 2 / 2) * deriv g z ^ 2 +
      (deriv G z - G z ^ 2 / 2)
  dsimp only [G, logDerivative]
  field_simp [hdg] <;> ring

end Bolza.KYBall.KYSchwarzianComposition

#print axioms Bolza.KYBall.KYSchwarzianComposition.comp
