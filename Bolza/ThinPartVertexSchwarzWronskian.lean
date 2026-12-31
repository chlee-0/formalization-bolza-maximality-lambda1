/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexEulerIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Abel's equation for the vertex Frobenius pair after removing the power at zero. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThinPartVertexSchwarzWronskian

open Complex Set
open ThinPartVertexChartConstants (a b c c2)
open ThinPartVertexDensityFactor (power power_ne)

local notation "A" => (a : ℂ)
local notation "B" => (b : ℂ)
local notation "C" => (c : ℂ)
local notation "d" => (1 - C)
local notation "e" => (c2 : ℂ)
local notation "h" => ThinPartVertexEulerIntegral.hEuler
local notation "H" => ThinPartVertexEulerIntegral.HEuler

/-- The normalized Wronskian extends to zero without a fractional power. -/
def normalized (z : ℂ) : ℂ :=
  d * h z * H z + z * (h z * deriv H z - deriv h z * H z)

/-- The two Gauss equations imply Abel's equation for the normalized Wronskian. -/
theorem normalized_ode (z : ℂ) (hz : z.re < 1)
    (hh : z * (1 - z) * deriv (deriv h) z + (C - (A + B + 1) * z) * deriv h z =
      A * B * h z)
    (hH : z * (1 - z) * deriv (deriv H) z +
      (1 + d - (A + B + 2 * d + 1) * z) * deriv H z = (A + d) * (B + d) * H z) :
    (1 - z) * deriv normalized z = e * normalized z := by
  have hhA := ThinPartVertexEulerIntegral.hEuler_analytic z hz
  have hHA := ThinPartVertexEulerIntegral.HEuler_analytic z hz
  have hhD := hhA.differentiableAt.hasDerivAt
  have hHD := hHA.differentiableAt.hasDerivAt
  have hhDD := hhA.deriv.differentiableAt.hasDerivAt
  have hHDD := hHA.deriv.differentiableAt.hasDerivAt
  have hd := ((hhD.const_mul d).mul hHD).add
    ((hasDerivAt_id z).mul ((hhD.mul hHDD).sub (hhDD.mul hHD)))
  rw [show deriv normalized z = _ from hd.deriv]
  have he : e = A + B + d := by
    simp [ThinPartVertexChartConstants.c2] <;> ring
  rw [he]
  unfold normalized
  simp only [id_eq, Pi.sub_apply, Pi.mul_apply]
  linear_combination h z * hH - H z * hh

/-- The normalization at zero fixes the exact integrating-factor constant on
the Euler half-plane, assuming the two Gauss equations there. -/
theorem normalized_formula (hh : ∀ z : ℂ, z.re < 1 →
      z * (1 - z) * deriv (deriv h) z + (C - (A + B + 1) * z) * deriv h z = A * B * h z)
    (hH : ∀ z : ℂ, z.re < 1 → z * (1 - z) * deriv (deriv H) z +
      (1 + d - (A + B + 2 * d + 1) * z) * deriv H z = (A + d) * (B + d) * H z)
    (z : ℂ) (hz : z.re < 1) : normalized z = d / power (1 - z) e := by
  let U : Set ℂ := {w | w.re < 1}
  let F := fun w : ℂ => power (1 - w) e * normalized w
  have hF (w : ℂ) (hw : w ∈ U) : HasDerivAt F 0 w := by
    have hn : w.re < 1 := hw
    have hRe : 0 < (1 - w).re := by
      simp only [sub_re, one_re]
      linarith
    have hcut : 1 - w ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hRe)
    have hne : 1 - w ≠ 0 := by
      intro hzero
      simp [hzero] at hRe
    have hp : HasDerivAt (fun v : ℂ => power (1 - v) e)
        (-(e / (1 - w)) * power (1 - w) e) w := by
      unfold power
      convert ((((hasDerivAt_log hcut).comp w
        ((hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id w))).mul_const e).cexp) using 1 <;>
        simp <;> ring
    have hD : DifferentiableAt ℂ normalized w := by
      have hu := ThinPartVertexEulerIntegral.hEuler_analytic w hn
      have hv := ThinPartVertexEulerIntegral.HEuler_analytic w hn
      exact (((differentiableAt_const d).mul hu.differentiableAt).mul hv.differentiableAt).add
        (differentiableAt_id.mul ((hu.differentiableAt.mul hv.deriv.differentiableAt).sub
          (hu.deriv.differentiableAt.mul hv.differentiableAt)))
    have hW := normalized_ode w hn (hh w hn) (hH w hn)
    have hzero : -(e / (1 - w)) * power (1 - w) e * normalized w +
        power (1 - w) e * deriv normalized w = 0 := by
      field_simp [hne]
      linear_combination power (1 - w) e * hW
    exact hzero ▸ hp.mul hD.hasDerivAt
  have hU : IsOpen U := isOpen_lt continuous_re continuous_const
  have hConv : Convex ℝ U := (convex_Iio (1 : ℝ)).linear_preimage Complex.reCLM.toLinearMap
  have h0 : (0 : ℂ) ∈ U := by norm_num [U]
  have hconst := hU.is_const_of_deriv_eq_zero hConv.isPreconnected
    (fun w hw => (hF w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hF w hw).deriv) hz h0
  have hh0 : h 0 = 1 := ThinPartVertexEulerIntegral.euler_zero _ _ _ (by norm_num) (by norm_num)
  have hH0 : H 0 = 1 := ThinPartVertexEulerIntegral.euler_zero _ _ _ (by norm_num) (by norm_num)
  have hval : F 0 = d := by
    simp [F, normalized, power, hh0, hH0]
  apply (eq_div_iff (power_ne (1 - z) e)).2
  simpa [F, mul_comm] using hconst.trans hval

end Bolza.ThinPartVertexSchwarzWronskian

#print axioms Bolza.ThinPartVertexSchwarzWronskian.normalized_ode
#print axioms Bolza.ThinPartVertexSchwarzWronskian.normalized_formula
