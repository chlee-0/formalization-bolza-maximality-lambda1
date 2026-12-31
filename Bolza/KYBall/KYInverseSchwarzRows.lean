/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.NativeChamberSchwarzGaussBasis

/-! Euler integral rows for the KY inverse Schwarz coordinate. The
Gauss variable is the fourth power of the affine branch coordinate. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYInverseSchwarzRows

open Complex Filter Topology
open ThinPartVertexEulerIntegral (euler euler_zero euler_analytic_halfplane)
open NativeChamberSchwarzGaussBasis (gaussAt)

private def fourthPowerGauge (w : ℂ) : ℂ := (1 - w) ^ (1 / 4 : ℂ)

def gaugedRow (H : ℂ → ℂ) (w : ℂ) : ℂ := fourthPowerGauge w * H w

def rowEquationAt (c : ℝ) (F : ℂ → ℂ) (w : ℂ) : Prop :=
  w * (1 - w) ^ 2 * deriv (deriv F) w + (c : ℂ) * (1 - w) ^ 2 * deriv F w +
    (3 / 16 : ℂ) * F w = 0

private theorem base_mem_slit {w : ℂ} (hw : w.re < 1) : 1 - w ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  left
  simpa only [sub_re, one_re] using sub_pos.mpr hw

private theorem power_derivative (s w : ℂ) (hw : w.re < 1) :
    HasDerivAt (fun v : ℂ => (1 - v) ^ s) (-(s * (1 - w) ^ (s - 1))) w := by
  have h : HasDerivAt (fun v : ℂ => 1 - v) (-1) w := by
    simpa only [id_eq] using (hasDerivAt_id w).const_sub (1 : ℂ)
  simpa only [mul_neg, mul_one] using h.cpow_const (c := s) (base_mem_slit hw)

/-- Removing the common quarter-power factor converts the ordinary
Euler equation to the equation for the two KY rows. -/
theorem gauge_gauss (a b c : ℝ) (hSum : a + b + 1 = c + 1 / 2)
    (hProd : a * b = c / 4 - 3 / 16) {H : ℂ → ℂ} {w : ℂ}
    (hw : w.re < 1) (hA : AnalyticAt ℂ H w) (hEq : gaussAt a b c H w) :
    rowEquationAt c (gaugedRow H) w := by
  let s : ℂ := 1 / 4
  let F : ℂ → ℂ := fun v => (1 - v) ^ s * H v
  have hD (v : ℂ) (hv : v.re < 1) (ha : AnalyticAt ℂ H v) :
      HasDerivAt F (-(s * (1 - v) ^ (s - 1)) * H v + (1 - v) ^ s * deriv H v) v :=
    (power_derivative s v hv).mul ha.differentiableAt.hasDerivAt
  have hNear : deriv F =ᶠ[𝓝 w] fun v =>
      -(s * (1 - v) ^ (s - 1)) * H v + (1 - v) ^ s * deriv H v := by
    filter_upwards [continuous_re.continuousAt.eventually_lt continuousAt_const hw,
      hA.eventually_analyticAt] with v hv ha
    exact (hD v hv ha).deriv
  have hFirst := (hD w hw hA).deriv
  have hSecond := (((((power_derivative (s - 1) w hw).const_mul s).neg).mul
    hA.differentiableAt.hasDerivAt).add
    ((power_derivative s w hw).mul hA.deriv.differentiableAt.hasDerivAt)).congr_of_eventuallyEq hNear
  have hD2 := hSecond.deriv
  simp only [Pi.neg_apply] at hD2
  have hn := slitPlane_ne_zero (base_mem_slit hw)
  have hPow (d : ℂ) : (1 - w) ^ (d - 1) = (1 - w) ^ d / (1 - w) := by
    rw [cpow_sub _ _ hn, cpow_one]
  rw [hPow (s - 1), hPow s] at hD2
  rw [hPow s] at hFirst
  have hSumC : (a : ℂ) + (b : ℂ) + 1 = (c : ℂ) + 1 / 2 := by
    have h := congrArg (fun x : ℝ => (x : ℂ)) hSum
    push_cast at h
    exact h
  have hProdC : (a : ℂ) * (b : ℂ) = (c : ℂ) / 4 - 3 / 16 := by
    have h := congrArg (fun x : ℝ => (x : ℂ)) hProd
    push_cast at h
    exact h
  unfold gaussAt at hEq
  rw [hSumC, hProdC] at hEq
  change w * (1 - w) ^ 2 * deriv (deriv F) w + (c : ℂ) * (1 - w) ^ 2 * deriv F w +
    (3 / 16 : ℂ) * F w = 0
  rw [hFirst, hD2]
  calc
    _ = ((1 - w) ^ s * (1 - w)) *
      (w * (1 - w) * deriv (deriv H) w + ((c : ℂ) - ((c : ℂ) + 1 / 2) * w) * deriv H w -
        ((c : ℂ) / 4 - 3 / 16) * H w) := by
      unfold F
      field_simp [hn]
      dsimp only [s]
      ring
    _ = 0 := by rw [hEq, sub_self, mul_zero]

/-- The lower and upper Euler rows for the coarse octagon coordinate. -/
def lowerEuler : ℂ → ℂ := euler (1 / 8) (1 / 4) (7 / 8)
def upperEuler : ℂ → ℂ := euler (1 / 4) (3 / 8) (9 / 8)

def lowerRow : ℂ → ℂ := gaugedRow lowerEuler
def upperRow : ℂ → ℂ := gaugedRow upperEuler

theorem lowerRow_zero : lowerRow 0 = 1 := by
  unfold lowerRow gaugedRow fourthPowerGauge lowerEuler
  rw [euler_zero _ _ _ (by norm_num) (by norm_num)]
  simp

theorem upperRow_zero : upperRow 0 = 1 := by
  unfold upperRow gaugedRow fourthPowerGauge upperEuler
  rw [euler_zero _ _ _ (by norm_num) (by norm_num)]
  simp

set_option maxHeartbeats 2000000 in
theorem lowerRow_equation {w : ℂ} (hw : w.re < 1) :
    rowEquationAt (7 / 8) lowerRow w := by
  have ha : AnalyticAt ℂ lowerEuler w := by
    unfold lowerEuler
    exact euler_analytic_halfplane (1 / 8) (1 / 4) (7 / 8)
      (by norm_num) (by norm_num) (by norm_num) w hw
  have hg : gaussAt (1 / 8) (1 / 4) (7 / 8) lowerEuler w := by
    unfold lowerEuler
    exact ThinPartVertexEulerGauss.euler_gauss (1 / 8) (1 / 4) (7 / 8)
      (by norm_num) (by norm_num) (by norm_num) w hw
  unfold lowerRow
  exact gauge_gauss (1 / 8) (1 / 4) (7 / 8) (H := lowerEuler) (by norm_num) (by norm_num) hw ha hg

set_option maxHeartbeats 2000000 in
theorem upperRow_equation {w : ℂ} (hw : w.re < 1) :
    rowEquationAt (9 / 8) upperRow w := by
  have ha : AnalyticAt ℂ upperEuler w := by
    unfold upperEuler
    exact euler_analytic_halfplane (1 / 4) (3 / 8) (9 / 8)
      (by norm_num) (by norm_num) (by norm_num) w hw
  have hg : gaussAt (1 / 4) (3 / 8) (9 / 8) upperEuler w := by
    unfold upperEuler
    exact ThinPartVertexEulerGauss.euler_gauss (1 / 4) (3 / 8) (9 / 8)
      (by norm_num) (by norm_num) (by norm_num) w hw
  unfold upperRow
  exact gauge_gauss (1 / 4) (3 / 8) (9 / 8) (H := upperEuler) (by norm_num) (by norm_num) hw ha hg

/-- The inverse coordinate is squared so its expression has no square-root
choice at the centre. The common gauge cancels from the ratio. -/
def squareInverse (C : ℝ) (z : ℂ) : ℂ :=
  z / (C : ℂ) * (upperEuler (z ^ 4) / lowerEuler (z ^ 4)) ^ 2

theorem squareInverse_eq_rows (C : ℝ) {z : ℂ} (hz : (z ^ 4).re < 1) :
    squareInverse C z = z / (C : ℂ) * (upperRow (z ^ 4) / lowerRow (z ^ 4)) ^ 2 := by
  have hn : fourthPowerGauge (z ^ 4) ≠ 0 :=
    by
      unfold fourthPowerGauge
      rw [cpow_def_of_ne_zero (slitPlane_ne_zero (base_mem_slit hz))]
      exact exp_ne_zero _
  simp only [squareInverse, upperRow, lowerRow, gaugedRow, mul_div_mul_left _ _ hn]

/-- A germ of the marked branch identity supplies the derivative
formula at every noncentral point of its domain. -/
theorem inverseBranch_derivative {C : ℝ} {zOfDisk : ℂ → ℂ} {ζ : ℂ} (hζ : ζ ≠ 0)
    (hz : DifferentiableAt ℂ zOfDisk ζ)
    (hg : DifferentiableAt ℂ (squareInverse C) (zOfDisk ζ))
    (he : (squareInverse C) ∘ zOfDisk =ᶠ[𝓝 ζ] (fun u : ℂ => u ^ 2)) :
    deriv (squareInverse C) (zOfDisk ζ) ≠ 0 ∧
      deriv zOfDisk ζ = 2 * ζ / deriv (squareInverse C) (zOfDisk ζ) := by
  have h := ((hasDerivAt_id ζ).pow 2).congr_of_eventuallyEq he
  have hChain := (hg.hasDerivAt.comp ζ hz.hasDerivAt).deriv
  rw [h.deriv] at hChain
  simp only [Nat.cast_ofNat, show 2 - 1 = (1 : ℕ) by decide, pow_one, id_eq, mul_one] at hChain
  have hn : deriv (squareInverse C) (zOfDisk ζ) ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at hChain
    exact mul_ne_zero (by norm_num) hζ hChain
  refine ⟨hn, (eq_div_iff hn).mpr ?_⟩
  rw [mul_comm]
  exact hChain.symm

end Bolza.KYBall.KYInverseSchwarzRows

#print axioms Bolza.KYBall.KYInverseSchwarzRows.gauge_gauss
#print axioms Bolza.KYBall.KYInverseSchwarzRows.lowerRow_equation
#print axioms Bolza.KYBall.KYInverseSchwarzRows.upperRow_equation
#print axioms Bolza.KYBall.KYInverseSchwarzRows.squareInverse_eq_rows
#print axioms Bolza.KYBall.KYInverseSchwarzRows.inverseBranch_derivative
