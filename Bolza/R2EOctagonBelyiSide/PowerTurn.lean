/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.TriangleCharts
public import Bolza.R2DCurvePeripheralMonodromy.Loops
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! Explicit lifting of a positive turn in the complex power coordinate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.PowerTurn

open Metric Set Topology
open scoped UpperHalfPlane
open Bolza.R2DCurvePeripheralMonodromy.Loops (turn turn_continuous turn_zero turn_one wave fullTurn)
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.CayleyRotation
open Bolza.R2EOctagonBelyiSide.LocalPower (powerCoordinate)
open Bolza.R2EOctagonBelyiSide.PowerDisk (upstairsDisk)
open Bolza.R2EOctagonBelyiSide.TriangleCharts
open ThinPartCayleySchwarz (fromDisk fromDisk_analyticAt toDisk)

def rootTurn (n : ℕ) (s : unitInterval) : ℂ := Complex.exp (turn s / n)

theorem rootTurn_continuous (n : ℕ) : Continuous (rootTurn n) :=
  Complex.continuous_exp.comp (turn_continuous.div_const (n : ℂ))

theorem rootTurn_norm (n : ℕ) (s : unitInterval) : ‖rootTurn n s‖ = 1 := by
  have he : turn s / (n : ℂ) =
      ((2 * Real.pi * (s : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    unfold turn fullTurn
    push_cast <;> ring
  rw [rootTurn, he, Complex.norm_exp_ofReal_mul_I]

theorem rootTurn_pow {n : ℕ} (hn : n ≠ 0) (s : unitInterval) : rootTurn n s ^ n = wave s := by
  rw [rootTurn, ← Complex.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn), wave]

@[simp] theorem rootTurn_zero (n : ℕ) : rootTurn n 0 = 1 := by
  rw [rootTurn, turn_zero, zero_div, Complex.exp_zero]

theorem rootTurn_eight_one :
    rootTurn 8 1 = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
  rw [rootTurn, turn_one, fullTurn]
  congr 1
  push_cast <;> norm_num <;> ring

theorem rootTurn_two_one : rootTurn 2 1 = -1 := by
  calc
    rootTurn 2 1 = Complex.exp ((Real.pi : ℂ) * Complex.I) := by
      rw [rootTurn, turn_one, fullTurn]
      congr 1
      norm_num <;> ring
    _ = -1 := Complex.exp_pi_mul_I

private theorem norm_twisted (n : ℕ) (v : C(unitInterval, ℂ)) (s : unitInterval) :
    ‖v s * rootTurn n s‖ = ‖v s‖ := by
  rw [norm_mul, rootTurn_norm, mul_one]

/-- Lift one positive turn, allowing a periodic factor in the powered chart. -/
theorem exists_power_turn_lift {z : ℍ} (P : PowerChartAt z) (g : triangleGroup)
    (hmotion : ∀ w : ℍ, toDisk z ((g : ℍ ≃ᵢ ℍ) w) = rootTurn P.degree 1 * toDisk z w)
    (v : C(unitInterval, ℂ)) (hv : ∀ s, ‖v s‖ < P.radius) (hperiod : v 1 = v 0) :
    ∃ Γ : C(unitInterval, ℍ), Γ 0 = fromDisk z (v 0) ∧
      Γ 1 = (g : ℍ ≃ᵢ ℍ) (fromDisk z (v 0)) ∧
      (∀ s, pTriangle (Γ s) ∈ P.chart.source) ∧
      ∀ s, P.chart (pTriangle (Γ s)) = (v s) ^ P.degree * wave s := by
  let f (s : unitInterval) := v s * rootTurn P.degree s
  have hc : Continuous f := v.continuous.mul (rootTurn_continuous P.degree)
  have hf (s : unitInterval) : ‖f s‖ < P.radius := by
    change ‖v s * rootTurn P.degree s‖ < P.radius
    rw [norm_twisted]
    exact hv s
  let Γ : C(unitInterval, ℍ) := ⟨fromDisk z ∘ f,
    continuous_iff_continuousAt.mpr fun s =>
      (fromDisk_analyticAt z (f s) ((hf s).trans P.radius_lt_one)).continuousAt.comp hc.continuousAt⟩
  have hΓ (s : unitInterval) : toDisk z (Γ s : ℂ) = f s :=
    toDisk_fromDisk z ((hf s).trans P.radius_lt_one)
  have hd (s : unitInterval) : Γ s ∈ upstairsDisk z P.radius := by
    change toDisk z (Γ s : ℂ) ∈ ball 0 P.radius
    rw [hΓ]
    exact mem_ball_zero_iff.mpr (hf s)
  have hsource (s : unitInterval) : pTriangle (Γ s) ∈ P.chart.source := by
    rw [P.source_eq]
    exact ⟨Γ s, hd s, rfl⟩
  refine ⟨Γ, ?_, ?_, hsource, fun s => ?_⟩
  · change fromDisk z (v 0 * rootTurn P.degree 0) = _
    rw [rootTurn_zero, mul_one]
  · apply toDisk_injective z
    change toDisk z (Γ 1 : ℂ) = toDisk z ((g : ℍ ≃ᵢ ℍ) (fromDisk z (v 0)))
    rw [hΓ, hmotion, toDisk_fromDisk z ((hv 0).trans P.radius_lt_one)]
    change v 1 * rootTurn P.degree 1 = rootTurn P.degree 1 * v 0
    rw [hperiod, mul_comm]
  · rw [P.chart_projection _ (hd s), powerCoordinate, hΓ]
    change (v s * rootTurn P.degree s) ^ P.degree = _
    rw [mul_pow, rootTurn_pow P.degree_pos.ne']

end Bolza.R2EOctagonBelyiSide.PowerTurn
