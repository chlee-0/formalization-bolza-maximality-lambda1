/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYSquareInverseGerm
import Bolza.KYBall.KYCoarseBranchSchwarzian

/-! Pull the two Euler rows directly to the regular marked parameter.
Both pulled-back rows solve one equation with zero first-derivative term. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYRamifiedEulerSchwarzian

open Complex Filter Set Topology
open KYInverseSchwarzRows
open KYRatioSchwarzian (schwarzian)
open KYSquareInverseGerm (ramifiedInverse)
open NativeChamberSchwarzGaussBasis (wronskian)
open ThinPartVertexEulerIntegral (euler_analytic_halfplane)
open private fourthPowerGauge base_mem_slit from Bolza.KYBall.KYInverseSchwarzRows
open private schwarzian_congr from Bolza.KYBall.KYCoarseBranchSchwarzian
open private quotient from Bolza.KYBall.KYSquareInverseGerm

private def P (u : ℂ) : ℂ := u ^ 8

private theorem power_derivative (u : ℂ) : HasDerivAt P (8 * u ^ 7) u := by
  convert (hasDerivAt_id u).pow 8 using 1 <;> first | rfl | norm_num

private theorem pullback_jet {H : ℂ → ℂ} {u : ℂ} (hH : AnalyticAt ℂ H (P u)) :
    deriv (H ∘ P) u = 8 * u ^ 7 * deriv H (P u) ∧
    deriv (deriv (H ∘ P)) u =
      64 * u ^ 14 * deriv (deriv H) (P u) + 56 * u ^ 6 * deriv H (P u) := by
  have hNear : deriv (H ∘ P) =ᶠ[𝓝 u] fun v => (8 * v ^ 7) * deriv H (P v) := by
    filter_upwards [(power_derivative u).continuousAt.eventually hH.eventually_analyticAt] with v hv
    rw [(hv.differentiableAt.hasDerivAt.comp v (power_derivative v)).deriv, mul_comm]
  have hp : HasDerivAt (fun v : ℂ => 8 * v ^ 7) (56 * u ^ 6) u := by
    convert ((hasDerivAt_id u).pow 7).const_mul (8 : ℂ) using 1 <;>
      first | rfl | norm_num [id_eq, mul_one] <;> ring
  have hProd := hp.mul (hH.deriv.differentiableAt.hasDerivAt.comp u (power_derivative u))
  change HasDerivAt (fun v => (8 * v ^ 7) * deriv H (P v)) _ u at hProd
  have hD := hProd.congr_of_eventuallyEq hNear
  refine ⟨hNear.eq_of_nhds, ?_⟩
  rw [hD.deriv]
  simp only [Function.comp_apply]
  ring

private theorem times_coordinate_second {H : ℂ → ℂ} {u : ℂ} (hH : AnalyticAt ℂ H u) :
    deriv (deriv (fun v => v * H v)) u = 2 * deriv H u + u * deriv (deriv H) u := by
  have hNear : deriv (fun v => v * H v) =ᶠ[𝓝 u] fun v => H v + v * deriv H v := by
    filter_upwards [hH.eventually_analyticAt] with v hv
    have hD := (hasDerivAt_id v).mul hv.differentiableAt.hasDerivAt
    change HasDerivAt (fun x => x * H x) (1 * H v + v * deriv H v) v at hD
    simpa only [one_mul] using hD.deriv
  have hSum := hH.differentiableAt.hasDerivAt.add
    ((hasDerivAt_id u).mul hH.deriv.differentiableAt.hasDerivAt)
  change HasDerivAt (fun v => H v + v * deriv H v) _ u at hSum
  have hd := hSum.congr_of_eventuallyEq hNear
  rw [hd.deriv]
  change deriv H u + (1 * deriv H u + u * deriv (deriv H) u) = _
  ring

private def lower (u : ℂ) : ℂ := lowerRow (P u)
private def upper (u : ℂ) : ℂ := u * upperRow (P u)
private def Q (u : ℂ) : ℂ := 12 * u ^ 6 / (1 - u ^ 8) ^ 2

private theorem gauge_analytic {w : ℂ} (hw : w.re < 1) :
    AnalyticAt ℂ fourthPowerGauge w :=
  (analyticAt_const.sub analyticAt_id).cpow analyticAt_const (base_mem_slit hw)

private theorem lower_analytic {w : ℂ} (hw : w.re < 1) : AnalyticAt ℂ lowerRow w :=
  (gauge_analytic hw).mul
    (euler_analytic_halfplane (1 / 8) (1 / 4) (7 / 8)
      (by norm_num) (by norm_num) (by norm_num) w hw)

private theorem upper_analytic {w : ℂ} (hw : w.re < 1) : AnalyticAt ℂ upperRow w :=
  (gauge_analytic hw).mul
    (euler_analytic_halfplane (1 / 4) (3 / 8) (9 / 8)
      (by norm_num) (by norm_num) (by norm_num) w hw)

private theorem lower_equation {u : ℂ} (hw : (P u).re < 1) :
    deriv (deriv lower) u + Q u * lower u = 0 := by
  have hd := (pullback_jet (lower_analytic hw)).2
  have he := lowerRow_equation hw
  unfold rowEquationAt at he
  have hn : 1 - P u ≠ 0 := slitPlane_ne_zero (base_mem_slit hw)
  change deriv (deriv (lowerRow ∘ P)) u + Q u * lowerRow (P u) = 0
  rw [hd]
  unfold Q P at *
  push_cast at he
  field_simp [hn]
  linear_combination 64 * u ^ 6 * he

private theorem upper_equation {u : ℂ} (hw : (P u).re < 1) :
    deriv (deriv upper) u + Q u * upper u = 0 := by
  have hA := upper_analytic hw
  have hP : AnalyticAt ℂ P u := analyticAt_id.pow 8
  obtain ⟨hd, hdd⟩ := pullback_jet hA
  have he := upperRow_equation hw
  unfold rowEquationAt at he
  have hn : 1 - P u ≠ 0 := slitPlane_ne_zero (base_mem_slit hw)
  change deriv (deriv (fun v => v * (upperRow ∘ P) v)) u + Q u * upper u = 0
  rw [times_coordinate_second (hA.comp hP), hd, hdd]
  unfold Q upper P at *
  push_cast at he
  field_simp [hn]
  linear_combination 64 * u ^ 7 * he

/-- The literal Euler inverse has the regular Schwarzian centered at the
marked ramified point. -/
theorem eventually_formula :
    ∀ᶠ u : ℂ in 𝓝 0, schwarzian ramifiedInverse u = 24 * u ^ 6 / (1 - u ^ 8) ^ 2 := by
  have hHalf : ∀ᶠ u : ℂ in 𝓝 0, (P u).re < 1 :=
    (continuous_re.comp (continuous_id.pow 8)).continuousAt.eventually_lt continuousAt_const (by simp)
  have hP : AnalyticAt ℂ P 0 := analyticAt_id.pow 8
  have hLow : AnalyticAt ℂ lower 0 := (lower_analytic hHalf.self_of_nhds).comp hP
  have hUpRow := (upper_analytic hHalf.self_of_nhds).comp hP
  have hUp : AnalyticAt ℂ upper 0 := (analyticAt_id : AnalyticAt ℂ (fun u : ℂ => u) 0).mul hUpRow
  have hL0 : lower 0 = 1 := by simpa only [lower, P, zero_pow (by decide : (8 : ℕ) ≠ 0)] using lowerRow_zero
  have hU0 : upper 0 = 0 := by simp [upper]
  have hdU : deriv upper 0 = 1 := by
    change deriv ((id : ℂ → ℂ) * (upperRow ∘ P)) 0 = 1
    rw [((hasDerivAt_id (0 : ℂ)).mul hUpRow.differentiableAt.hasDerivAt).deriv]
    simp [P, upperRow_zero]
  have hW0 : wronskian lower upper 0 ≠ 0 := by simp [wronskian, hL0, hU0, hdU]
  have hWc : ContinuousAt (wronskian lower upper) 0 :=
    ((hLow.mul hUp.deriv).sub (hLow.deriv.mul hUp)).continuousAt
  have heq : ramifiedInverse =ᶠ[𝓝 (0 : ℂ)] fun u => upper u / lower u := by
    filter_upwards [hHalf] with u hu
    have hg : fourthPowerGauge (P u) ≠ 0 := by
      unfold fourthPowerGauge
      rw [cpow_def_of_ne_zero (slitPlane_ne_zero (base_mem_slit hu))]
      exact exp_ne_zero _
    unfold ramifiedInverse quotient upper lower upperRow lowerRow gaugedRow
    rw [mul_div_assoc, mul_div_mul_left _ _ hg]
    change u * (upperEuler ((u ^ 2) ^ 4) / lowerEuler ((u ^ 2) ^ 4)) =
      u * (upperEuler (u ^ 8) / lowerEuler (u ^ 8))
    rw [show (u ^ 2) ^ 4 = u ^ 8 from (pow_mul u 2 4).symm]
  have hLn : lower 0 ≠ 0 := by rw [hL0]; exact one_ne_zero
  filter_upwards [hLow.eventually_analyticAt, hUp.eventually_analyticAt,
    hLow.continuousAt.eventually_ne hLn, hWc.eventually_ne hW0,
    hHalf.eventually_nhds, heq.eventuallyEq_nhds] with u hlu huu hln hW hHalfu hequ
  have hL : ∀ᶠ v in 𝓝 u, deriv (deriv lower) v + (0 : ℂ) * deriv lower v + Q v * lower v = 0 :=
    hHalfu.mono fun v hv => by simpa only [zero_mul, add_zero] using lower_equation hv
  have hU : ∀ᶠ v in 𝓝 u, deriv (deriv upper) v + (0 : ℂ) * deriv upper v + Q v * upper v = 0 :=
    hHalfu.mono fun v hv => by simpa only [zero_mul, add_zero] using upper_equation hv
  rw [schwarzian_congr hequ,
    KYRatioSchwarzian.ratio lower upper (fun _ => 0) Q hlu huu analyticAt_const hln hW hL hU]
  simp [Q, ← mul_div_assoc, ← mul_assoc, show (2 : ℂ) * 12 = 24 by norm_num]

end Bolza.KYBall.KYRamifiedEulerSchwarzian

#print axioms Bolza.KYBall.KYRamifiedEulerSchwarzian.eventually_formula
