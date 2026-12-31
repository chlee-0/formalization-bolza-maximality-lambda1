/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexEulerGauss
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Euler Schwarz germs in the three literal runner charts. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeChamberSchwarzGerms

open Complex Filter Set Topology
open ThinPartVertexEulerIntegral (euler euler_zero euler_analytic_halfplane)
open ThinPartVertexDensityFactor (power power_ne)

inductive Chart where
  | vertex
  | face
  | edge

namespace Chart

def order : Chart → ℕ
  | vertex => 8
  | face => 3
  | edge => 2

def secondOrder : Chart → ℕ
  | vertex | face => 2
  | edge => 3

def thirdOrder : Chart → ℕ
  | vertex => 3
  | face | edge => 8

def c (q : Chart) : ℝ := 1 - 1 / q.order

def alpha₂ (q : Chart) : ℝ := 1 - 1 / q.secondOrder

def alpha₃ (q : Chart) : ℝ := 1 - 1 / q.thirdOrder

def a (q : Chart) : ℝ := (q.c + q.alpha₂ - q.alpha₃) / 2

def b (q : Chart) : ℝ := (q.c + q.alpha₂ + q.alpha₃ - 2) / 2

def c₂ (q : Chart) : ℝ := q.a + q.b - q.c + 1

def upperA (q : Chart) : ℝ := q.c₂ - q.a

def upperB (q : Chart) : ℝ := q.c₂ - q.b

def upperC (q : Chart) : ℝ := q.c₂ - q.a - q.b + 1

def lowerEuler (q : Chart) : ℂ → ℂ := euler q.a q.b q.c

def upperEuler (q : Chart) : ℂ → ℂ := euler q.upperA q.upperB q.upperC

/-- The two rows of each chart are the literal parameters used by the
runner, in the runner's argument order. -/
theorem parameters :
    (vertex.a, vertex.b, vertex.c, vertex.upperA, vertex.upperB, vertex.upperC) =
      (17/48, 1/48, 7/8, 7/48, 23/48, 9/8) ∧
    (face.a, face.b, face.c, face.upperA, face.upperB, face.upperC) =
      (7/48, 1/48, 2/3, 17/48, 23/48, 4/3) ∧
    (edge.a, edge.b, edge.c, edge.upperA, edge.upperB, edge.upperC) =
      (7/48, 1/48, 1/2, 25/48, 31/48, 3/2) := by
  norm_num [a, b, c, c₂, alpha₂, alpha₃, upperA, upperB, upperC,
    order, secondOrder, thirdOrder]

private theorem lower_guards (q : Chart) : 0 ≤ q.a ∧ 0 < q.b ∧ 0 < q.c - q.b := by
  cases q <;> norm_num [a, b, c, alpha₂, alpha₃, order, secondOrder, thirdOrder]

private theorem upper_guards (q : Chart) :
    0 ≤ q.upperA ∧ 0 < q.upperB ∧ 0 < q.upperC - q.upperB := by
  cases q <;> norm_num [a, b, c, c₂, alpha₂, alpha₃, upperA, upperB, upperC,
    order, secondOrder, thirdOrder]

theorem lower_analytic (q : Chart) : AnalyticOnNhd ℂ q.lowerEuler {w | w.re < 1} :=
  euler_analytic_halfplane _ _ _ (lower_guards q).1 (lower_guards q).2.1 (lower_guards q).2.2

theorem upper_analytic (q : Chart) : AnalyticOnNhd ℂ q.upperEuler {w | w.re < 1} :=
  euler_analytic_halfplane _ _ _ (upper_guards q).1 (upper_guards q).2.1 (upper_guards q).2.2

theorem lower_zero (q : Chart) : q.lowerEuler 0 = 1 :=
  euler_zero _ _ _ (lower_guards q).2.1 (lower_guards q).2.2

theorem upper_zero (q : Chart) : q.upperEuler 0 = 1 :=
  euler_zero _ _ _ (upper_guards q).2.1 (upper_guards q).2.2

variable (q : Chart)

local notation "A₀" => (q.a : ℂ)
local notation "B₀" => (q.b : ℂ)
local notation "C₀" => (q.c : ℂ)
local notation "d₀" => (1 - C₀)
local notation "e₀" => (q.c₂ : ℂ)
local notation "h₀" => q.lowerEuler
local notation "h₁" => q.upperEuler

/-- The normalized Wronskian removes the fractional power at the chart center. -/
def wronskian (z : ℂ) : ℂ :=
  d₀ * h₀ z * h₁ z + z * (h₀ z * deriv h₁ z - deriv h₀ z * h₁ z)

private theorem wronskian_ode (z : ℂ) (hz : z.re < 1) :
    (1 - z) * deriv q.wronskian z = e₀ * q.wronskian z := by
  have hL : z * (1 - z) * deriv (deriv h₀) z + (C₀ - (A₀ + B₀ + 1) * z) * deriv h₀ z =
      A₀ * B₀ * h₀ z :=
    ThinPartVertexEulerGauss.euler_gauss _ _ _ (lower_guards q).1 (lower_guards q).2.1
      (lower_guards q).2.2 z hz
  have hU : z * (1 - z) * deriv (deriv h₁) z +
      ((q.upperC : ℂ) - ((q.upperA : ℂ) + (q.upperB : ℂ) + 1) * z) * deriv h₁ z =
      (q.upperA : ℂ) * (q.upperB : ℂ) * h₁ z :=
    ThinPartVertexEulerGauss.euler_gauss _ _ _ (upper_guards q).1 (upper_guards q).2.1
      (upper_guards q).2.2 z hz
  rw [show (q.upperA : ℂ) = B₀ + d₀ by unfold upperA c₂; push_cast; ring,
    show (q.upperB : ℂ) = A₀ + d₀ by unfold upperB c₂; push_cast; ring,
    show (q.upperC : ℂ) = 1 + d₀ by unfold upperC c₂; push_cast; ring] at hU
  have hLA := q.lower_analytic z hz
  have hUA := q.upper_analytic z hz
  have hLD := hLA.differentiableAt.hasDerivAt
  have hUD := hUA.differentiableAt.hasDerivAt
  have hd := ((hLD.const_mul d₀).mul hUD).add
    ((hasDerivAt_id z).mul
      ((hLD.mul hUA.deriv.differentiableAt.hasDerivAt).sub
        (hLA.deriv.differentiableAt.hasDerivAt.mul hUD)))
  rw [show deriv q.wronskian z = _ from hd.deriv,
    show e₀ = A₀ + B₀ + d₀ by unfold c₂; push_cast; ring]
  unfold wronskian
  simp only [id_eq, Pi.sub_apply, Pi.mul_apply]
  linear_combination h₀ z * hU - h₁ z * hL

/-- Both actual Euler solutions give the runner's normalized Wronskian on
its half-plane, for each of the three chart orders. -/
theorem wronskian_formula (z : ℂ) (hz : z.re < 1) :
    q.wronskian z = d₀ / power (1 - z) e₀ := by
  let U : Set ℂ := {w | w.re < 1}
  let F := fun w : ℂ => power (1 - w) e₀ * q.wronskian w
  have hF (w : ℂ) (hw : w ∈ U) : HasDerivAt F 0 w := by
    have hn : w.re < 1 := hw
    have hRe : 0 < (1 - w).re := by simp only [sub_re, one_re]; linarith
    have hcut : 1 - w ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hRe)
    have hp : HasDerivAt (fun v : ℂ => power (1 - v) e₀)
        (-(e₀ / (1 - w)) * power (1 - w) e₀) w := by
      unfold power
      convert ((((hasDerivAt_log hcut).comp w
        ((hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id w))).mul_const e₀).cexp) using 1 <;>
        simp <;> ring
    have hD : DifferentiableAt ℂ q.wronskian w := by
      have hu := q.lower_analytic w hn
      have hv := q.upper_analytic w hn
      exact (((differentiableAt_const d₀).mul hu.differentiableAt).mul hv.differentiableAt).add
        (differentiableAt_id.mul ((hu.differentiableAt.mul hv.deriv.differentiableAt).sub
          (hu.deriv.differentiableAt.mul hv.differentiableAt)))
    have hW := q.wronskian_ode w hn
    have hzero : -(e₀ / (1 - w)) * power (1 - w) e₀ * q.wronskian w +
        power (1 - w) e₀ * deriv q.wronskian w = 0 := by
      field_simp [slitPlane_ne_zero hcut]
      linear_combination power (1 - w) e₀ * hW
    exact hzero ▸ hp.mul hD.hasDerivAt
  have hU : IsOpen U := isOpen_lt continuous_re continuous_const
  have hConv : Convex ℝ U := (convex_Iio (1 : ℝ)).linear_preimage Complex.reCLM.toLinearMap
  have h0 : (0 : ℂ) ∈ U := by norm_num [U]
  have hconst := hU.is_const_of_deriv_eq_zero hConv.isPreconnected
    (fun w hw => (hF w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hF w hw).deriv) hz h0
  have hval : F 0 = d₀ := by simp [F, wronskian, power, q.lower_zero, q.upper_zero]
  apply (eq_div_iff (power_ne (1 - z) e₀)).2
  simpa [F, mul_comm] using hconst.trans hval

/-- The normalized quotient in a ramified coordinate `u` with `ζ = u^m`.
The argument avoids choosing a principal fractional power at `u = 0`. -/
def ramifiedDisk (κ : ℝ) (u : ℂ) : ℂ :=
  (κ : ℂ) * u * (h₁ (u ^ q.order) / h₀ (u ^ q.order))

private theorem order_ne_zero : q.order ≠ 0 := by cases q <;> decide

private theorem ramified_ratio_analytic :
    AnalyticAt ℂ (fun u : ℂ => h₁ (u ^ q.order) / h₀ (u ^ q.order)) 0 := by
  have hRe : (0 : ℂ).re < 1 := by norm_num
  have hRatio := (q.upper_analytic 0 hRe).div (q.lower_analytic 0 hRe)
    (by rw [q.lower_zero]; exact one_ne_zero)
  have hp : AnalyticAt ℂ (fun u : ℂ => u ^ q.order) 0 := analyticAt_id.pow _
  have hAt : AnalyticAt ℂ (fun u : ℂ => h₁ u / h₀ u) ((0 : ℂ) ^ q.order) := by
    rw [zero_pow q.order_ne_zero]
    exact hRatio
  exact hAt.comp (f := fun u : ℂ => u ^ q.order) (x := (0 : ℂ)) hp

theorem ramified_analytic (κ : ℝ) : AnalyticAt ℂ (q.ramifiedDisk κ) 0 :=
  (analyticAt_const.mul analyticAt_id).mul q.ramified_ratio_analytic

theorem ramified_hasDerivAt (κ : ℝ) : HasDerivAt (q.ramifiedDisk κ) (κ : ℂ) 0 := by
  let ratio := fun u : ℂ => h₁ (u ^ q.order) / h₀ (u ^ q.order)
  have hRatio' : DifferentiableAt ℂ ratio 0 := q.ramified_ratio_analytic.differentiableAt
  have hval : ratio 0 = 1 := by simp [ratio, zero_pow q.order_ne_zero, q.lower_zero, q.upper_zero]
  have hd := ((hasDerivAt_id (0 : ℂ)).const_mul (κ : ℂ)).mul hRatio'.hasDerivAt
  convert hd using 1 <;> first | rfl | simp [id_eq, hval]

/-- In the ramified coordinate, a whole neighborhood maps into the disk. -/
theorem ramified_disk_near_zero (κ : ℝ) :
    ∀ᶠ u in 𝓝 (0 : ℂ), ‖q.ramifiedDisk κ u‖ < 1 := by
  have hval : q.ramifiedDisk κ 0 = 0 := by simp [ramifiedDisk]
  exact ((q.ramified_analytic κ).continuousAt.norm.eventually
    (Iio_mem_nhds (show ‖q.ramifiedDisk κ 0‖ < (1 : ℝ) by rw [hval]; norm_num)))

end Chart

end Bolza.NativeChamberSchwarzGerms

#print axioms Bolza.NativeChamberSchwarzGerms.Chart.parameters
#print axioms Bolza.NativeChamberSchwarzGerms.Chart.wronskian_formula
#print axioms Bolza.NativeChamberSchwarzGerms.Chart.ramified_analytic
#print axioms Bolza.NativeChamberSchwarzGerms.Chart.ramified_hasDerivAt
#print axioms Bolza.NativeChamberSchwarzGerms.Chart.ramified_disk_near_zero
