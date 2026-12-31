/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYRatioSchwarzian
import Bolza.KYBall.KYInverseSchwarzFrobenius
import Batteries.Tactic.OpenPrivate

/-! The analytic KY Frobenius ratio has the coarse octagon Schwarzian. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYFrobeniusSchwarzian

open Complex Filter Topology
open KYInverseSchwarzRows (lowerRow upperRow lowerEuler upperEuler gaugedRow rowEquationAt
  lowerRow_equation)
open KYInverseSchwarzFrobenius (upperRow_shifted)
open KYRatioSchwarzian (schwarzian)
open NativeChamberSchwarzGaussBasis (wronskian)
open ThinPartVertexEulerIntegral (euler_analytic_halfplane)

open private fourthPowerGauge from Bolza.KYBall.KYInverseSchwarzRows

def shiftedUpper (w : ℂ) : ℂ := w ^ (1 / 8 : ℂ) * upperRow w

private theorem base_slit {w : ℂ} (hw : w.re < 1) : 1 - w ∈ slitPlane := by
  exact mem_slitPlane_iff.mpr (Or.inl (by simpa only [sub_re, one_re] using sub_pos.mpr hw))

private theorem gauge_analytic {w : ℂ} (hw : w.re < 1) :
    AnalyticAt ℂ fourthPowerGauge w := by
  have harg : AnalyticAt ℂ (fun v : ℂ => 1 - v) w := analyticAt_const.sub analyticAt_id
  exact harg.cpow analyticAt_const (base_slit hw)

private def P (w : ℂ) : ℂ := (7 / 8 : ℂ) / w
private def Q (w : ℂ) : ℂ := 3 / (16 * w * (1 - w) ^ 2)

private theorem normalized_row {w : ℂ} {f : ℂ → ℂ} (hw : w ≠ 0) (h₁ : 1 - w ≠ 0)
    (he : rowEquationAt (7 / 8) f w) :
    deriv (deriv f) w + P w * deriv f w + Q w * f w = 0 := by
  unfold rowEquationAt at he
  have hc : ((7 / 8 : ℝ) : ℂ) = (7 / 8 : ℂ) := by norm_num
  rw [hc] at he
  calc
    _ = (w * (1 - w) ^ 2 * deriv (deriv f) w +
        (7 / 8 : ℂ) * (1 - w) ^ 2 * deriv f w + (3 / 16 : ℂ) * f w) /
        (w * (1 - w) ^ 2) := by
      unfold P Q
      field_simp [hw, h₁] <;> ring
    _ = 0 := by rw [he, zero_div]

/-- At points where the ratio is a local coordinate, the two literal
Euler rows give the rational Schwarzian of the coarse octagon equation.
This statement has no geometric identification of the inverse branch. -/
theorem ratio_schwarzian {w : ℂ} (hw : w ∈ slitPlane) (hR : w.re < 1)
    (hLower : lowerRow w ≠ 0) (hW : wronskian lowerRow shiftedUpper w ≠ 0) :
    schwarzian (fun v => shiftedUpper v / lowerRow v) w =
      (63 / 128 : ℂ) / w ^ 2 + 3 / (8 * w * (1 - w) ^ 2) := by
  have hl : AnalyticAt ℂ lowerRow w := by
    unfold lowerRow gaugedRow lowerEuler
    exact (gauge_analytic hR).mul
      (euler_analytic_halfplane (1 / 8) (1 / 4) (7 / 8)
        (by norm_num) (by norm_num) (by norm_num) w hR)
  have hu : AnalyticAt ℂ shiftedUpper w := by
    unfold shiftedUpper upperRow gaugedRow upperEuler
    exact (analyticAt_id.cpow analyticAt_const hw).mul ((gauge_analytic hR).mul
      (euler_analytic_halfplane (1 / 4) (3 / 8) (9 / 8)
        (by norm_num) (by norm_num) (by norm_num) w hR))
  have hSlit : ∀ᶠ v in 𝓝 w, v ∈ slitPlane := isOpen_slitPlane.mem_nhds hw
  have hN : ∀ᶠ v in 𝓝 w, v ∈ slitPlane ∧ v.re < 1 :=
    hSlit.and
      (continuous_re.continuousAt.eventually_lt continuousAt_const hR)
  have hz := slitPlane_ne_zero hw
  have h₁ := slitPlane_ne_zero (base_slit hR)
  have hP : AnalyticAt ℂ P w := analyticAt_const.div analyticAt_id hz
  rw [KYRatioSchwarzian.ratio lowerRow shiftedUpper P Q hl hu hP hLower hW
    (hN.mono fun _ hv => normalized_row (slitPlane_ne_zero hv.1)
      (slitPlane_ne_zero (base_slit hv.2)) (lowerRow_equation hv.2))
    (hN.mono fun _ hv => normalized_row (slitPlane_ne_zero hv.1)
      (slitPlane_ne_zero (base_slit hv.2)) (upperRow_shifted hv.1 hv.2))]
  have hD : deriv P w = -(7 / 8 : ℂ) / w ^ 2 := by
    have h := ((hasDerivAt_const w (7 / 8 : ℂ)).div (hasDerivAt_id w) hz).deriv
    change deriv P w = _ at h
    simpa using h
  rw [hD]
  exact KYRatioSchwarzian.coarse_normal_form hz h₁

end Bolza.KYBall.KYFrobeniusSchwarzian

#print axioms Bolza.KYBall.KYFrobeniusSchwarzian.ratio_schwarzian
