/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors
SPDX-License-Identifier: Apache-2.0

Adapted from https://github.com/TauCetiProject/TauCeti at
f98bd9c3c208db35fc8f57a4d28b8c152fb83008,
TauCeti/AlgebraicTopology/ThricePuncturedSphere/CyclicCover.lean, lines 232–317.
Changes: divide the radicand by its base value, use the same single-valued logarithm
for the nonwinding factor on both circles, and work directly with the R2c equation subtype.
-/
module

public import Bolza.R2DCurvePeripheralMonodromy.Loops
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace Bolza.R2DCurvePeripheralMonodromy.Lift

open Bolza.R2CCyclicCoverIdentification.Base
open Bolza.R2DCurvePeripheralMonodromy.Loops

/-- The nonwinding factor normalized to have value 1 at both endpoints. -/
def otherFactor (s : unitInterval) : ℂ := 2 - wave s

private theorem otherFactor_continuous : Continuous otherFactor :=
  continuous_const.sub wave_continuous

private theorem otherFactor_slitPlane (s : unitInterval) : otherFactor s ∈ Complex.slitPlane := by
  have hre := Complex.re_le_norm (wave s)
  rw [norm_wave] at hre
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  rw [otherFactor, Complex.sub_re, show (2 : ℂ).re = 2 by norm_num]
  linarith

private theorem otherFactor_zero : otherFactor 0 = 1 := by
  rw [otherFactor, wave_zero]
  norm_num

private theorem otherFactor_one : otherFactor 1 = 1 := by
  rw [otherFactor, wave_one]
  norm_num

theorem radicand_loop0 (s : unitInterval) :
    radicand (loop0 s) = radicand basePt * (wave s ^ 1 * otherFactor s ^ 4) := by
  simp only [radicand, coe_loop0, otherFactor]
  change wave s / 2 * (wave s / 2 - 1) ^ 4 =
    (1 / 2 : ℂ) * (1 / 2 - 1) ^ 4 * (wave s ^ 1 * (2 - wave s) ^ 4)
  ring

theorem radicand_loop1 (s : unitInterval) :
    radicand (loop1 s) = radicand basePt * (wave s ^ 4 * otherFactor s ^ 1) := by
  simp only [radicand, coe_loop1, otherFactor]
  change (1 - wave s / 2) * (1 - wave s / 2 - 1) ^ 4 =
    (1 / 2 : ℂ) * (1 / 2 - 1) ^ 4 * (wave s ^ 4 * (2 - wave s) ^ 1)
  ring

/-- The eighth root of the normalized radicand along a peripheral loop.
The winding factor has the continuous logarithm given by turn. -/
def liftMultiplier (m n : ℕ) (s : unitInterval) : ℂ :=
  Complex.exp (((m : ℂ) * turn s + (n : ℂ) * Complex.log (otherFactor s)) / 8)

theorem liftMultiplier_continuous (m n : ℕ) : Continuous (liftMultiplier m n) :=
  Complex.continuous_exp.comp
    (((continuous_const.mul turn_continuous).add
      (continuous_const.mul (otherFactor_continuous.clog otherFactor_slitPlane))).div_const 8)

theorem liftMultiplier_pow (m n : ℕ) (s : unitInterval) :
    liftMultiplier m n s ^ 8 = wave s ^ m * otherFactor s ^ n := by
  rw [liftMultiplier, exp_div_eight_pow, Complex.exp_add, Complex.exp_natCast_mul,
    Complex.exp_natCast_mul, Complex.exp_log (Complex.slitPlane_ne_zero (otherFactor_slitPlane s))] <;>
    rfl

theorem liftMultiplier_zero (m n : ℕ) : liftMultiplier m n 0 = 1 := by
  simp only [liftMultiplier, turn_zero, otherFactor_zero, Complex.log_one, mul_zero, add_zero,
    zero_div, Complex.exp_zero]

theorem liftMultiplier_one (m n : ℕ) :
    liftMultiplier m n 1 = Complex.exp (fullTurn / 8) ^ m := by
  rw [liftMultiplier, turn_one, otherFactor_one, Complex.log_one, mul_zero, add_zero,
    ← Complex.exp_natCast_mul]
  congr 1
  ring

/-- Lift a peripheral circle from any chosen eighth root over the base point. -/
def peripheralLift (γ : Path basePt basePt) (m n : ℕ)
    (hγ : ∀ s : unitInterval, radicand (γ s) = radicand basePt * (wave s ^ m * otherFactor s ^ n))
    (w : ℂ) (hw : w ^ 8 = radicand basePt) : C(unitInterval, Z) where
  toFun s := ⟨(γ s, w * liftMultiplier m n s), by
    rw [mul_pow, hw, liftMultiplier_pow, hγ]⟩
  continuous_toFun :=
    (γ.continuous.prodMk (continuous_const.mul (liftMultiplier_continuous m n))).subtype_mk _

end Bolza.R2DCurvePeripheralMonodromy.Lift
