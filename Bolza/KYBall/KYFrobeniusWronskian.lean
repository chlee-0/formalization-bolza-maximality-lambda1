/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYFrobeniusSchwarzian
import Bolza.NativeChamberSchwarzEulerNonzero
import Batteries.Tactic.OpenPrivate

/-! The normalized Wronskian for the literal KY Euler rows. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYFrobeniusWronskian

open Complex Filter Topology KYInverseSchwarzRows
open KYFrobeniusSchwarzian (shiftedUpper)
open NativeChamberSchwarzGaussBasis (wronskian)
open ThinPartVertexEulerIntegral (euler_analytic_halfplane)
open NativeChamberSchwarzEulerNonzero (euler_re_pos)

open private gauge_analytic base_slit from Bolza.KYBall.KYFrobeniusSchwarzian
open private fourthPowerGauge from Bolza.KYBall.KYInverseSchwarzRows

private theorem lower_analytic {w : ℂ} (hw : w.re < 1) : AnalyticAt ℂ lowerRow w := by
  unfold lowerRow gaugedRow lowerEuler
  exact (gauge_analytic hw).mul
    (euler_analytic_halfplane (1 / 8) (1 / 4) (7 / 8) (by norm_num) (by norm_num) (by norm_num) w hw)

private theorem upper_analytic {w : ℂ} (hw : w.re < 1) : AnalyticAt ℂ upperRow w := by
  unfold upperRow gaugedRow upperEuler
  exact (gauge_analytic hw).mul
    (euler_analytic_halfplane (1 / 4) (3 / 8) (9 / 8) (by norm_num) (by norm_num) (by norm_num) w hw)

private theorem gauge_ne {w : ℂ} (hw : w.re < 1) : fourthPowerGauge w ≠ 0 := by
  unfold fourthPowerGauge
  rw [cpow_def_of_ne_zero (slitPlane_ne_zero (base_slit hw))]
  exact exp_ne_zero _

theorem lower_ne {w : ℂ} (hw : w.re < 1) : lowerRow w ≠ 0 := by
  have hp : 0 < (lowerEuler w).re :=
    euler_re_pos (1 / 8) (1 / 4) (7 / 8) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) w hw
  exact mul_ne_zero (gauge_ne hw) (by intro h; simpa [h] using hp)

theorem upper_ne {w : ℂ} (hw : w.re < 1) : upperRow w ≠ 0 := by
  have hp : 0 < (upperEuler w).re :=
    euler_re_pos (1 / 4) (3 / 8) (9 / 8) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) w hw
  exact mul_ne_zero (gauge_ne hw) (by intro h; simpa [h] using hp)

/-- The factor remaining after the singular power of the shifted Wronskian
is extracted. It is defined at zero. -/
def regularFactor (w : ℂ) : ℂ :=
  (1 / 8 : ℂ) * lowerRow w * upperRow w + w * wronskian lowerRow upperRow w

private theorem factor_hasDerivAt {w : ℂ} (hw : w.re < 1) :
    HasDerivAt regularFactor 0 w := by
  let f := lowerRow
  let g := upperRow
  have hf := lower_analytic hw
  have hg := upper_analytic hw
  let A := f w * deriv (deriv g) w - deriv (deriv f) w * g w
  have hW : HasDerivAt (wronskian f g) A w := by
    unfold wronskian
    convert (hf.differentiableAt.hasDerivAt.mul hg.deriv.differentiableAt.hasDerivAt).sub
      (hf.deriv.differentiableAt.hasDerivAt.mul hg.differentiableAt.hasDerivAt) using 1
    dsimp only [A]
    ring
  let D := (1 / 8 : ℂ) * deriv f w * g w + (1 / 8 : ℂ) * f w * deriv g w +
      wronskian f g w + w * A
  have hD : HasDerivAt regularFactor D w := by
    unfold regularFactor
    convert (((hf.differentiableAt.hasDerivAt.const_mul (1 / 8 : ℂ)).mul
      hg.differentiableAt.hasDerivAt).add ((hasDerivAt_id w).mul hW)) using 1
    · funext z
      simp only [Pi.add_apply, Pi.mul_apply, id_eq, f, g]
    · simp only [D, id_eq, one_mul] <;> ring
  have hF := lowerRow_equation hw
  have hG := upperRow_equation hw
  unfold rowEquationAt at hF hG
  change w * (1 - w)^2 * deriv (deriv f) w +
    (((7 / 8 : ℝ) : ℂ)) * (1 - w)^2 * deriv f w + (3 / 16 : ℂ) * f w = 0 at hF
  change w * (1 - w)^2 * deriv (deriv g) w +
    (((9 / 8 : ℝ) : ℂ)) * (1 - w)^2 * deriv g w + (3 / 16 : ℂ) * g w = 0 at hG
  push_cast at hF hG
  have hZero : (1 - w)^2 * D = 0 := by
    unfold D A wronskian
    linear_combination f w * hG - g w * hF
  have hD₀ := (mul_eq_zero.mp hZero).resolve_left (pow_ne_zero _ (slitPlane_ne_zero (base_slit hw)))
  exact hD₀ ▸ hD

/-- The scalar Wronskian factor is constant throughout the entire Euler
half-plane, including at the ramification center. -/
theorem regularFactor_eq {w : ℂ} (hw : w.re < 1) : regularFactor w = 1 / 8 := by
  let U : Set ℂ := {z | z.re < 1}
  have hU : IsOpen U := isOpen_lt continuous_re continuous_const
  have hConv : Convex ℝ U := (convex_Iio (1 : ℝ)).linear_preimage Complex.reCLM.toLinearMap
  have h0 : (0 : ℂ) ∈ U := by norm_num [U]
  have hconst := hU.is_const_of_deriv_eq_zero hConv.isPreconnected
    (fun z hz => (factor_hasDerivAt hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (factor_hasDerivAt hz).deriv) hw h0
  exact hconst.trans (by simp [regularFactor, lowerRow_zero, upperRow_zero])

/-- The shifted Frobenius rows have an explicit Wronskian on the slit
half-plane. -/
theorem wronskian_eq {w : ℂ} (hs : w ∈ slitPlane) (hw : w.re < 1) :
    wronskian lowerRow shiftedUpper w = w ^ (-7 / 8 : ℂ) / 8 := by
  let s : ℂ := 1 / 8
  have hPow : HasDerivAt (fun v : ℂ => v ^ s) (s * w ^ (s - 1)) w := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id w).cpow_const (c := s) hs
  have hD : deriv shiftedUpper w =
      s * w ^ (s - 1) * upperRow w + w ^ s * deriv upperRow w :=
    (hPow.mul (upper_analytic hw).differentiableAt.hasDerivAt).deriv
  have hShift : w ^ s = w ^ (s - 1) * w := by
    rw [cpow_sub _ _ (slitPlane_ne_zero hs), cpow_one, div_mul_cancel₀ _ (slitPlane_ne_zero hs)]
  calc
    _ = w ^ (s - 1) * regularFactor w := by
      unfold wronskian
      rw [hD]
      change lowerRow w * (s * w ^ (s - 1) * upperRow w + w ^ s * deriv upperRow w) -
        deriv lowerRow w * (w ^ s * upperRow w) = _
      rw [hShift]
      unfold regularFactor wronskian s
      ring
    _ = _ := by
      rw [regularFactor_eq hw, show s - 1 = (-7 / 8 : ℂ) by norm_num [s]]
      ring

/-- The Schwarzian formula needs only the literal slit and half-plane
conditions. The lower Euler row is nonzero on that half-plane. -/
theorem schwarzian_on_slit {w : ℂ} (hs : w ∈ slitPlane) (hw : w.re < 1) :
    KYRatioSchwarzian.schwarzian (fun v => shiftedUpper v / lowerRow v) w =
      (63 / 128 : ℂ) / w ^ 2 + 3 / (8 * w * (1 - w) ^ 2) := by
  apply KYFrobeniusSchwarzian.ratio_schwarzian hs hw (lower_ne hw)
  rw [wronskian_eq hs hw, cpow_def_of_ne_zero (slitPlane_ne_zero hs)]
  exact div_ne_zero (exp_ne_zero _) (by norm_num)

end Bolza.KYBall.KYFrobeniusWronskian

#print axioms Bolza.KYBall.KYFrobeniusWronskian.lower_ne
#print axioms Bolza.KYBall.KYFrobeniusWronskian.upper_ne
#print axioms Bolza.KYBall.KYFrobeniusWronskian.regularFactor_eq
#print axioms Bolza.KYBall.KYFrobeniusWronskian.wronskian_eq
#print axioms Bolza.KYBall.KYFrobeniusWronskian.schwarzian_on_slit
