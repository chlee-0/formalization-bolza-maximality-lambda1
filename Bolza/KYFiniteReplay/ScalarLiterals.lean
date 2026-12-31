/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.ScalarConstants

open Basic (Interval)

def piInterval : Interval :=
  ⟨314159265358979323846 / 10 ^ 20, 314159265358979323847 / 10 ^ 20⟩

theorem pi_contains : piInterval.contains Real.pi := by
  constructor
  · have h := Real.pi_gt_d20
    norm_num [piInterval] at *
    exact h.le
  · have h := Real.pi_lt_d20
    norm_num [piInterval] at *
    exact h.le

def aLower : ℚ := 1680681499849 / 2 ^ 40
def aUpper : ℚ := 1680681499850 / 2 ^ 40
def yLower : ℚ := 1079942561861 / 2 ^ 40
def yUpper : ℚ := 1079942561862 / 2 ^ 40

def ratioInterval : Interval := ⟨yLower / (2 * aUpper), yUpper / (2 * aLower)⟩

end Bolza.KYFiniteReplay.ScalarConstants
