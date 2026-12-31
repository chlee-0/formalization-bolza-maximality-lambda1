/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYSchwarzianComposition
import Mathlib.Analysis.Calculus.DSlope

/-! Schwarzian of an ordinary analytic root, in terms of its regular
power coordinate. This expression is independent of the selected root. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KYSchwarzianRoot

open Filter Topology
open KYRatioSchwarzian (schwarzian logDerivative)

private theorem power_derivative (n : ℕ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => w ^ (n + 1)) ((n + 1 : ℂ) * z ^ n) z := by
  have h := (hasDerivAt_id z).pow (n + 1)
  change HasDerivAt (fun w : ℂ => w ^ (n + 1)) _ z at h
  simpa only [id_eq, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one] using h

private theorem power_potential (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    schwarzian (fun w : ℂ => w ^ (n + 2)) z =
      (1 - (n + 2 : ℂ) ^ 2) / (2 * z ^ 2) := by
  let k : ℂ := (n + 1 : ℂ)
  let m : ℂ := (n + 2 : ℂ)
  have hm : m ≠ 0 := by
    change (n + 2 : ℂ) ≠ 0
    exact_mod_cast (show n + 2 ≠ 0 by omega)
  have hFirst : deriv (fun w : ℂ => w ^ (n + 2)) = fun w => m * w ^ (n + 1) := by
    funext w
    simpa only [m, Nat.cast_add, Nat.cast_one, add_assoc, show (1 + 1 : ℂ) = 2 by norm_num]
      using (power_derivative (n + 1) w).deriv
  have hLog : logDerivative (deriv (fun w : ℂ => w ^ (n + 2))) =ᶠ[𝓝 z]
      (fun w => k / w) := by
    filter_upwards [continuousAt_id.eventually_ne hz] with w hw
    have hD : HasDerivAt (fun v : ℂ => m * v ^ (n + 1)) (m * (k * w ^ n)) w :=
      (power_derivative n w).const_mul m
    unfold logDerivative
    rw [hFirst, hD.deriv]
    change m * (k * w ^ n) / (m * w ^ (n + 1)) = k / w
    have hw' : w ≠ 0 := hw
    apply (div_eq_div_iff (mul_ne_zero hm (pow_ne_zero _ hw')) hw').mpr
    rw [show w ^ (n + 1) = w ^ n * w from pow_succ w n]
    ring
  have hD : HasDerivAt (fun w : ℂ => k / w) (-k / z ^ 2) z := by
    have h := (hasDerivAt_const z k).div (hasDerivAt_id z) hz
    change HasDerivAt (fun w : ℂ => k / w) _ z at h
    simpa only [id_eq, zero_mul, mul_one, zero_sub] using h
  unfold schwarzian
  rw [hLog.deriv_eq, hLog.self_of_nhds, hD.deriv]
  dsimp only [k]
  field_simp [hz] <;> ring

/-- If the regular coordinate is the `(n+2)`-th power of a nonzero
ordinary inverse root, then the Schwarzian of the root is the Schwarzian
of the coordinate plus the normalized logarithmic-derivative term. -/
theorem root_potential (n : ℕ) {g B : ℂ → ℂ} {z : ℂ}
    (hg : AnalyticAt ℂ g z) (hg₀ : g z ≠ 0) (hg₁ : deriv g z ≠ 0)
    (hPow : (fun w => g w ^ (n + 2)) =ᶠ[𝓝 z] B) :
    schwarzian g z = schwarzian B z +
      (1 - ((n + 2 : ℂ)⁻¹) ^ 2) / 2 * (deriv B z / B z) ^ 2 := by
  let m : ℂ := (n + 2 : ℂ)
  have hm : m ≠ 0 := by
    change (n + 2 : ℂ) ≠ 0
    exact_mod_cast (show n + 2 ≠ 0 by omega)
  let P (w : ℂ) := w ^ (n + 2)
  have hP : AnalyticAt ℂ P (g z) := analyticAt_id.pow _
  have hPd : HasDerivAt P (m * g z ^ (n + 1)) (g z) := by
    simpa only [P, m, Nat.cast_add, Nat.cast_one, add_assoc, show (1 + 1 : ℂ) = 2 by norm_num]
      using power_derivative (n + 1) (g z)
  have hP₁ : deriv P (g z) ≠ 0 := by rw [hPd.deriv]; exact mul_ne_zero hm (pow_ne_zero _ hg₀)
  have hEq : P ∘ g =ᶠ[𝓝 z] B := hPow
  have hS : schwarzian (P ∘ g) z = schwarzian B z := by
    have hLog : logDerivative (deriv (P ∘ g)) =ᶠ[𝓝 z] logDerivative (deriv B) := by
      filter_upwards [hEq.deriv.eventuallyEq_nhds] with w hw
      unfold logDerivative
      rw [hw.deriv_eq, hw.self_of_nhds]
    unfold schwarzian
    rw [hLog.deriv_eq, hLog.self_of_nhds]
  have hChain := KYSchwarzianComposition.comp hP hg hP₁ hg₁
  rw [hS, power_potential n hg₀] at hChain
  have hd := (hPd.comp z hg.differentiableAt.hasDerivAt).congr_of_eventuallyEq hEq.symm
  have hb : B z = g z ^ (n + 2) := hPow.self_of_nhds.symm
  have hRatio : deriv B z / B z = m * (deriv g z / g z) := by
    rw [hd.deriv, hb, show g z ^ (n + 2) = g z ^ (n + 1) * g z from pow_succ _ _]
    field_simp [hg₀, pow_ne_zero _ hg₀] <;> ring
  rw [hRatio]
  change schwarzian g z = schwarzian B z + (1 - m⁻¹ ^ 2) / 2 *
    (m * (deriv g z / g z)) ^ 2
  change schwarzian B z = (1 - m ^ 2) / (2 * g z ^ 2) * deriv g z ^ 2 +
    schwarzian g z at hChain
  rw [hChain]
  field_simp [hm, hg₀] <;> ring

/-- The logarithmic-derivative term of a regular coordinate with a simple
zero supplies the complete coefficient of the inverse's double pole. -/
theorem tendsto_regular_pole (k : ℂ) {B : ℂ → ℂ} {p : ℂ}
    (hB : AnalyticAt ℂ B p) (hB₀ : B p = 0) (hB₁ : deriv B p ≠ 0) :
    Tendsto (fun w => (w - p) ^ 2 *
      (schwarzian B w + k * (deriv B w / B w) ^ 2)) (𝓝[≠] p) (𝓝 k) := by
  have hSchwarz : ContinuousAt (schwarzian B) p := by
    have hLog : AnalyticAt ℂ (logDerivative (deriv B)) p :=
      hB.deriv.deriv.div hB.deriv hB₁
    exact (hLog.deriv.sub ((hLog.pow 2).div analyticAt_const (by norm_num))).continuousAt
  have hSlope : ContinuousAt (dslope B p) p :=
    continuousAt_dslope_same.mpr hB.differentiableAt
  have hSlopeVal : dslope B p p = deriv B p := by simp
  have hSlopeNe : dslope B p p ≠ 0 := by rwa [hSlopeVal]
  have hProduct : ContinuousAt
      (fun w => (w - p) ^ 2 * schwarzian B w + k * (deriv B w / dslope B p w) ^ 2) p :=
    (((continuousAt_id.sub continuousAt_const).pow 2).mul hSchwarz).add
      (continuousAt_const.mul ((hB.deriv.continuousAt.div hSlope hSlopeNe).pow 2))
  have hlim : Tendsto
      (fun w => (w - p) ^ 2 * schwarzian B w + k * (deriv B w / dslope B p w) ^ 2)
      (𝓝[≠] p) (𝓝 k) := by
    simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, hSlopeVal,
      div_self hB₁, one_pow, mul_one, zero_add] using hProduct.tendsto.mono_left nhdsWithin_le_nhds
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin, (hSlope.eventually_ne hSlopeNe).filter_mono nhdsWithin_le_nhds]
    with w hwp hww
  have hwp' : w ≠ p := hwp
  have hs : dslope B p w = B w / (w - p) := by rw [dslope_of_ne _ hwp', slope_def_field, hB₀, sub_zero]
  rw [hs] at hww ⊢
  have hwB : B w ≠ 0 := fun h => hww (by simp [h])
  field_simp [sub_ne_zero.mpr hwp', hwB] <;> ring

end Bolza.KYBall.KYSchwarzianRoot

#print axioms Bolza.KYBall.KYSchwarzianRoot.root_potential
#print axioms Bolza.KYBall.KYSchwarzianRoot.tendsto_regular_pole
