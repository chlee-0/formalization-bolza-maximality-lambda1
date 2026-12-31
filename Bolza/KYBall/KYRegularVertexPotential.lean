/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYSchwarzianComposition

/-! The order-eight ramified coordinate removes the coarse vertex pole. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYRegularVertexPotential

open Filter Topology
open KYRatioSchwarzian (logDerivative schwarzian)

private def power (z : ℂ) : ℂ := z ^ 8

private theorem power_hasDerivAt (z : ℂ) :
    HasDerivAt power (8 * z ^ 7) z := by
  convert (hasDerivAt_id z).pow 8 using 1 <;> first | rfl | norm_num

private theorem schwarzian_power {z : ℂ} (hz : z ≠ 0) :
    schwarzian power z = -(63 / 2 : ℂ) / z ^ 2 := by
  have hFirst : deriv power = fun w => 8 * w ^ 7 :=
    funext fun w => (power_hasDerivAt w).deriv
  have hSecond (w : ℂ) : HasDerivAt (fun v : ℂ => 8 * v ^ 7) (56 * w ^ 6) w := by
    convert ((hasDerivAt_id w).pow 7).const_mul (8 : ℂ) using 1 <;>
      first | rfl | norm_num [id_eq, mul_one] <;> ring
  have hLog : logDerivative (deriv power) =ᶠ[𝓝 z] fun w => 7 / w := by
    filter_upwards [continuousAt_id.eventually_ne hz] with w hw
    unfold logDerivative
    rw [hFirst, (hSecond w).deriv]
    field_simp [hw] <;> ring
  have hDeriv : HasDerivAt (fun w : ℂ => 7 / w) (-7 / z ^ 2) z := by
    convert (hasDerivAt_const z (7 : ℂ)).div (hasDerivAt_id z) hz using 1 <;>
      first | rfl | simp [id_eq, mul_one]
  unfold schwarzian
  rw [hLog.deriv_eq, hLog.self_of_nhds, hDeriv.deriv]
  field_simp [hz] <;> ring

/-- In the regular variable, the inverse-square singularity from the
coarse equation cancels the Schwarzian of the eighth power. -/
theorem ramified_schwarzian {f : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0) (h₁ : 1 - z ^ 8 ≠ 0)
    (hf : AnalyticAt ℂ f (z ^ 8)) (hf' : deriv f (z ^ 8) ≠ 0)
    (hS : schwarzian f (z ^ 8) =
      (63 / 128 : ℂ) / (z ^ 8) ^ 2 + 3 / (8 * z ^ 8 * (1 - z ^ 8) ^ 2)) :
    schwarzian (fun v => f (v ^ 8)) z = 24 * z ^ 6 / (1 - z ^ 8) ^ 2 := by
  have hg : AnalyticAt ℂ power z := analyticAt_id.pow 8
  have hg' : deriv power z ≠ 0 := by
    rw [(power_hasDerivAt z).deriv]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hz)
  change schwarzian (f ∘ power) z = _
  rw [KYSchwarzianComposition.comp hf hg hf' hg', schwarzian_power hz, (power_hasDerivAt z).deriv]
  change schwarzian f (z ^ 8) * (8 * z ^ 7) ^ 2 + (-(63 / 2 : ℂ)) / z ^ 2 = _
  rw [hS]
  field_simp [hz, h₁] <;> ring

end Bolza.KYBall.KYRegularVertexPotential

#print axioms Bolza.KYBall.KYRegularVertexPotential.ramified_schwarzian
