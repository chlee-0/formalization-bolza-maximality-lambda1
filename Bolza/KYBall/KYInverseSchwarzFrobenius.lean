/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYInverseSchwarzRows

/-! Put the two analytic KY rows in the same coarse octagon equation. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYInverseSchwarzFrobenius

open Complex Filter Topology
open KYInverseSchwarzRows (rowEquationAt upperRow upperRow_equation)
open ThinPartVertexEulerIntegral (euler_analytic_halfplane)

private theorem power_derivative (s w : ℂ) (hw : w ∈ slitPlane) :
    HasDerivAt (fun v : ℂ => v ^ s) (s * w ^ (s - 1)) w := by
  simpa only [id_eq, mul_one] using (hasDerivAt_id w).cpow_const (c := s) hw

/-- Multiplication by the eighth-root factor shifts the upper row
to the equation of the lower row. -/
theorem shift_row {H : ℂ → ℂ} {w : ℂ} (hw : w ∈ slitPlane)
    (hA : AnalyticAt ℂ H w) (hEq : rowEquationAt (9 / 8) H w) :
    rowEquationAt (7 / 8) (fun v : ℂ => v ^ (1 / 8 : ℂ) * H v) w := by
  let s : ℂ := 1 / 8
  let F : ℂ → ℂ := fun v => v ^ s * H v
  have hD (v : ℂ) (hv : v ∈ slitPlane) (ha : AnalyticAt ℂ H v) :
      HasDerivAt F (s * v ^ (s - 1) * H v + v ^ s * deriv H v) v :=
    (power_derivative s v hv).mul ha.differentiableAt.hasDerivAt
  have hNear : deriv F =ᶠ[𝓝 w] fun v =>
      s * v ^ (s - 1) * H v + v ^ s * deriv H v := by
    filter_upwards [isOpen_slitPlane.mem_nhds hw, hA.eventually_analyticAt] with v hv ha
    exact (hD v hv ha).deriv
  have hFirst := (hD w hw hA).deriv
  have hSecond := ((((power_derivative (s - 1) w hw).const_mul s).mul
    hA.differentiableAt.hasDerivAt).add
    ((power_derivative s w hw).mul hA.deriv.differentiableAt.hasDerivAt)).congr_of_eventuallyEq hNear
  have hD2 := hSecond.deriv
  have hn := slitPlane_ne_zero hw
  have hPow (k : ℂ) : w ^ (k - 1) = w ^ k / w := by
    rw [cpow_sub _ _ hn, cpow_one]
  rw [hPow (s - 1), hPow s] at hD2
  rw [hPow s] at hFirst
  unfold rowEquationAt at hEq ⊢
  change w * (1 - w) ^ 2 * deriv (deriv F) w + _ * (1 - w) ^ 2 * deriv F w +
    (3 / 16 : ℂ) * F w = 0
  rw [hFirst, hD2]
  push_cast at hEq ⊢
  calc
    _ = w ^ s *
        (w * (1 - w) ^ 2 * deriv (deriv H) w + (9 / 8 : ℂ) * (1 - w) ^ 2 *
          deriv H w + (3 / 16 : ℂ) * H w) := by
      unfold F
      field_simp [hn]
      dsimp only [s]
      ring
    _ = 0 := by rw [hEq, mul_zero]

/-- The shifted literal Euler row solves the common equation on the
part of its half-plane away from the cut for the eighth-root factor. -/
theorem upperRow_shifted {w : ℂ} (hw : w ∈ slitPlane) (hR : w.re < 1) :
    rowEquationAt (7 / 8) (fun v : ℂ => v ^ (1 / 8 : ℂ) * upperRow v) w := by
  have hbase : 1 - w ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    simpa only [sub_re, one_re] using sub_pos.mpr hR
  have harg : AnalyticAt ℂ (fun v : ℂ => 1 - v) w := analyticAt_const.sub analyticAt_id
  have hEuler := euler_analytic_halfplane (1 / 4) (3 / 8) (9 / 8)
    (by norm_num) (by norm_num) (by norm_num) w hR
  apply shift_row hw _ (upperRow_equation hR)
  exact (harg.cpow analyticAt_const hbase).mul hEuler

end Bolza.KYBall.KYInverseSchwarzFrobenius

#print axioms Bolza.KYBall.KYInverseSchwarzFrobenius.shift_row
#print axioms Bolza.KYBall.KYInverseSchwarzFrobenius.upperRow_shifted
