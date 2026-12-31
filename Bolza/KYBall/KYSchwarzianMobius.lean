/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYSchwarzianComposition

/-! Schwarzian invariance under the fractional-linear branch changes. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYSchwarzianMobius

open Filter Topology
open KYRatioSchwarzian (logDerivative schwarzian)

/-- Fractional-linear coordinate change in the complex affine chart. -/
def mobius (a b c d : ℂ) (z : ℂ) : ℂ := (a * z + b) / (c * z + d)

private theorem hasDerivAt_mobius (a b c d z : ℂ) (hz : c * z + d ≠ 0) :
    HasDerivAt (mobius a b c d) ((a * d - b * c) / (c * z + d) ^ 2) z := by
  have h₁ : HasDerivAt (fun w : ℂ => a * w + b) a z := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id z).const_mul a).add_const b
  have h₂ : HasDerivAt (fun w : ℂ => c * w + d) c z := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id z).const_mul c).add_const d
  convert h₁.div h₂ hz using 1 <;> first | rfl | ring

private theorem analyticAt_mobius (a b c d z : ℂ) (hz : c * z + d ≠ 0) :
    AnalyticAt ℂ (mobius a b c d) z := by
  have h₁ : AnalyticAt ℂ (fun w : ℂ => a * w + b) z :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have h₂ : AnalyticAt ℂ (fun w : ℂ => c * w + d) z :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  exact h₁.div h₂ hz

theorem schwarzian_mobius (a b c d z : ℂ) (hz : c * z + d ≠ 0)
    (hdet : a * d - b * c ≠ 0) : schwarzian (mobius a b c d) z = 0 := by
  let D (w : ℂ) := c * w + d
  let Δ := a * d - b * c
  have hD (w : ℂ) : HasDerivAt D c w := by
    simpa only [D, id_eq, mul_one] using ((hasDerivAt_id w).const_mul c).add_const d
  have hNear : ∀ᶠ w in 𝓝 z, D w ≠ 0 := (hD z).continuousAt.eventually_ne hz
  have hFirst : deriv (mobius a b c d) =ᶠ[𝓝 z] fun w => Δ / D w ^ 2 :=
    hNear.mono fun w hw => (hasDerivAt_mobius a b c d w hw).deriv
  have hLog : logDerivative (deriv (mobius a b c d)) =ᶠ[𝓝 z] fun w => -2 * c / D w := by
    filter_upwards [hNear, hFirst.eventuallyEq_nhds] with w hw hwEq
    have hd := (hasDerivAt_const w Δ).div ((hD w).pow 2) (pow_ne_zero _ hw)
    change HasDerivAt (fun v => Δ / D v ^ 2) _ w at hd
    unfold logDerivative
    rw [hwEq.deriv_eq, hwEq.self_of_nhds, hd.deriv]
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_mul, zero_sub]
    have hΔ : Δ ≠ 0 := hdet
    field_simp [hw, hΔ] <;> ring
  have hSlope := (hasDerivAt_const z (-2 * c)).div (hD z) hz
  change HasDerivAt (fun v => -2 * c / D v) _ z at hSlope
  unfold schwarzian
  rw [hLog.deriv_eq, hLog.self_of_nhds, hSlope.deriv]
  have hDz : D z ≠ 0 := hz
  field_simp [hDz] <;> ring

/-- Postcomposing with a regular Möbius map leaves the inverse branch
Schwarzian unchanged. -/
theorem postcompose {f : ℂ → ℂ} {z a b c d : ℂ} (hf : AnalyticAt ℂ f z)
    (hdf : deriv f z ≠ 0) (hz : c * f z + d ≠ 0) (hdet : a * d - b * c ≠ 0) :
    schwarzian (mobius a b c d ∘ f) z = schwarzian f z := by
  have hm : deriv (mobius a b c d) (f z) ≠ 0 := by
    rw [(hasDerivAt_mobius a b c d (f z) hz).deriv]
    exact div_ne_zero hdet (pow_ne_zero _ hz)
  rw [KYSchwarzianComposition.comp (analyticAt_mobius a b c d (f z) hz) hf hm hdf,
    schwarzian_mobius a b c d (f z) hz hdet, zero_mul, zero_add]

end Bolza.KYBall.KYSchwarzianMobius

#print axioms Bolza.KYBall.KYSchwarzianMobius.schwarzian_mobius
#print axioms Bolza.KYBall.KYSchwarzianMobius.postcompose
