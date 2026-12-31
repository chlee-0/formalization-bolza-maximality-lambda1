/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors
SPDX-License-Identifier: Apache-2.0

Adapted from https://github.com/TauCetiProject/TauCeti at
f98bd9c3c208db35fc8f57a4d28b8c152fb83008,
TauCeti/AlgebraicTopology/ThricePuncturedSphere/PeripheralLoops.lean, lines 71–109 and 174–200.
Changes: use the R2c base subtype and give the loops directly by the complex exponential.
-/
module

public import Bolza.R2CCyclicCoverIdentification.Base
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace Bolza.R2DCurvePeripheralMonodromy.Loops

open Bolza.R2CCyclicCoverIdentification.Base

/-- The common base point of the two peripheral loops. -/
def basePt : U := ⟨1 / 2, by
  change (1 / 2 : ℂ) ≠ 0 ∧ (1 / 2 : ℂ) ≠ 1
  norm_num⟩

def fullTurn : ℂ := 2 * (Real.pi : ℂ) * Complex.I

def turn (s : unitInterval) : ℂ := fullTurn * ((s : ℝ) : ℂ)

theorem turn_continuous : Continuous turn :=
  continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtypeVal)

theorem turn_zero : turn 0 = 0 := by
  change fullTurn * ((0 : ℝ) : ℂ) = 0
  simp

theorem turn_one : turn 1 = fullTurn := by
  change fullTurn * ((1 : ℝ) : ℂ) = fullTurn
  simp

def wave (s : unitInterval) : ℂ := Complex.exp (turn s)

theorem wave_continuous : Continuous wave := Complex.continuous_exp.comp turn_continuous

theorem wave_zero : wave 0 = 1 := by rw [wave, turn_zero, Complex.exp_zero]

theorem wave_one : wave 1 = 1 := by
  rw [wave, turn_one, fullTurn, Complex.exp_two_pi_mul_I]

theorem norm_wave (s : unitInterval) : ‖wave s‖ = 1 := by
  have h : turn s = ((2 * Real.pi * (s : ℝ) : ℝ) : ℂ) * Complex.I := by
    simp only [turn, fullTurn, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [wave, h, Complex.norm_exp_ofReal_mul_I]

theorem halfWave_mem (s : unitInterval) : wave s / 2 ∈ puncturedPlane := by
  have hn : ‖wave s / 2‖ = (1 / 2 : ℝ) := by
    rw [norm_div, norm_wave, Complex.norm_two]
  change wave s / 2 ≠ 0 ∧ wave s / 2 ≠ 1
  constructor <;> intro h <;> rw [h] at hn <;> norm_num at hn

theorem one_sub_halfWave_mem (s : unitInterval) : 1 - wave s / 2 ∈ puncturedPlane := by
  have h := halfWave_mem s
  change wave s / 2 ≠ 0 ∧ wave s / 2 ≠ 1 at h
  change 1 - wave s / 2 ≠ 0 ∧ 1 - wave s / 2 ≠ 1
  refine ⟨sub_ne_zero.mpr h.2.symm, fun he => h.1 ?_⟩
  have he' := congrArg (fun z : ℂ => 1 - z) he
  simpa only [sub_sub_cancel, sub_self] using he'

/-- The positive loop about 0, given by s ↦ exp(2πis)/2 for 0 ≤ s ≤ 1. -/
def loop0 : Path basePt basePt where
  toFun s := ⟨wave s / 2, halfWave_mem s⟩
  continuous_toFun := (wave_continuous.div_const 2).subtype_mk _
  source' := Subtype.ext (show wave 0 / 2 = (1 : ℂ) / 2 by rw [wave_zero])
  target' := Subtype.ext (show wave 1 / 2 = (1 : ℂ) / 2 by rw [wave_one])

/-- The positive loop about 1, given by s ↦ 1 - exp(2πis)/2 for 0 ≤ s ≤ 1. -/
def loop1 : Path basePt basePt where
  toFun s := ⟨1 - wave s / 2, one_sub_halfWave_mem s⟩
  continuous_toFun := (continuous_const.sub (wave_continuous.div_const 2)).subtype_mk _
  source' := Subtype.ext (show 1 - wave 0 / 2 = (1 : ℂ) / 2 by rw [wave_zero]; ring)
  target' := Subtype.ext (show 1 - wave 1 / 2 = (1 : ℂ) / 2 by rw [wave_one]; ring)

theorem coe_loop0 (s : unitInterval) : (loop0 s : ℂ) = wave s / 2 := rfl

theorem coe_loop1 (s : unitInterval) : (loop1 s : ℂ) = 1 - wave s / 2 := rfl

def periph0 : FundamentalGroup U basePt := FundamentalGroup.fromPath (.mk loop0)

def periph1 : FundamentalGroup U basePt := FundamentalGroup.fromPath (.mk loop1)

/-- The path γ.trans δ traverses γ on the first half of the interval and δ on the
second half, each at twice its original speed. In the fundamental group, δ * γ has this order. -/
theorem path_product (γ δ : Path basePt basePt) :
    FundamentalGroup.fromPath (.mk (γ.trans δ)) =
      FundamentalGroup.fromPath (.mk δ) * FundamentalGroup.fromPath (.mk γ) := rfl

/-- The convention for the remaining peripheral class is σ∞ σ₁ σ₀ = 1. -/
def periphInf : FundamentalGroup U basePt := (periph1 * periph0)⁻¹

theorem peripheral_product : periphInf * periph1 * periph0 = 1 := by
  rw [periphInf, mul_assoc, inv_mul_cancel]

theorem exp_div_eight_pow (z : ℂ) : Complex.exp (z / 8) ^ 8 = Complex.exp z := by
  rw [← Complex.exp_natCast_mul 8 _, Nat.cast_ofNat, mul_div_cancel₀ z (by norm_num : (8 : ℂ) ≠ 0)]

end Bolza.R2DCurvePeripheralMonodromy.Loops
