/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.HyperbolicRounding
import Bolza.KYFiniteReplay.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.HyperbolicLookup

open Basic (Interval)
open HyperbolicRounding (scale parityBounds)

private def argumentLower (x : ℚ) : ℕ := (⌊(scale : ℚ) * x⌋ : ℤ).toNat
private def argumentUpper (x : ℚ) : ℕ := (⌈(scale : ℚ) * x⌉ : ℤ).toNat

private theorem argument_bounds {x : ℚ} (hx : 0 ≤ x) :
    (argumentLower x : ℝ) ≤ scale * (x : ℝ) ∧ scale * (x : ℝ) ≤ (argumentUpper x : ℝ) := by
  let y : ℚ := (scale : ℚ) * x
  have h0 : 0 ≤ y := mul_nonneg (Nat.cast_nonneg _) hx
  have hlo : 0 ≤ (⌊y⌋ : ℤ) := Int.floor_nonneg.mpr h0
  have hhi : 0 ≤ (⌈y⌉ : ℤ) := by exact_mod_cast h0.trans (Int.le_ceil y)
  have hL : (argumentLower x : ℚ) ≤ y := by
    have h : ((argumentLower x : ℕ) : ℤ) = ⌊y⌋ := Int.toNat_of_nonneg hlo
    convert Int.floor_le y using 1
    exact_mod_cast h
  have hU : y ≤ (argumentUpper x : ℚ) := by
    have h : ((argumentUpper x : ℕ) : ℤ) = ⌈y⌉ := Int.toNat_of_nonneg hhi
    convert Int.le_ceil y using 1
    exact_mod_cast h
  constructor
  · have hc : ((argumentLower x : ℚ) : ℝ) ≤ (y : ℝ) := Rat.cast_le.mpr hL
    simpa only [y, Rat.cast_mul, Rat.cast_natCast] using hc
  · have hc : (y : ℝ) ≤ ((argumentUpper x : ℚ) : ℝ) := Rat.cast_le.mpr hU
    simpa only [y, Rat.cast_mul, Rat.cast_natCast] using hc

private def scaledInterval (b : ℕ × ℕ) : Interval :=
  ⟨(b.1 : ℚ) / scale, (b.2 : ℚ) / scale⟩

private theorem scaledInterval_contains {b : ℕ × ℕ} {y : ℝ}
    (hlo : (b.1 : ℝ) ≤ scale * y) (hhi : scale * y ≤ (b.2 : ℝ)) :
    (scaledInterval b).contains y := by
  have hs : 0 < (scale : ℝ) := by norm_num [scale]
  have hL := (div_le_iff₀ hs).2 (by rwa [mul_comm y] : (b.1 : ℝ) ≤ y * scale)
  have hU := (le_div_iff₀ hs).2 (by rwa [mul_comm y] : y * scale ≤ (b.2 : ℝ))
  exact ⟨by simpa only [scaledInterval, Rat.cast_div, Rat.cast_natCast] using hL,
    by simpa only [scaledInterval, Rat.cast_div, Rat.cast_natCast] using hU⟩

/-- A scalar lookup using the source's dyadic Taylor evaluator. -/
def cosh (x : ℚ) : Option Interval :=
  if 0 ≤ x ∧ x ≤ 4 then
    some (scaledInterval (parityBounds (argumentLower x) (argumentUpper x) 31 0))
  else none

def sinh (x : ℚ) : Option Interval :=
  if 0 ≤ x ∧ x ≤ 4 then
    some (scaledInterval (parityBounds (argumentLower x) (argumentUpper x) 30 1))
  else none

theorem cosh_sound {x : ℚ} {I : Interval} (h : cosh x = some I) :
    I.contains (Real.cosh (x : ℝ)) := by
  unfold cosh at h
  split at h
  · rename_i hx
    obtain rfl := Option.some.inj h
    have hb := argument_bounds hx.1
    have hr := HyperbolicRounding.cosh_contains (by exact_mod_cast hx.1)
      (by exact_mod_cast hx.2) hb.1 hb.2
    exact scaledInterval_contains hr.1 hr.2
  · cases h

theorem sinh_sound {x : ℚ} {I : Interval} (h : sinh x = some I) :
    I.contains (Real.sinh (x : ℝ)) := by
  unfold sinh at h
  split at h
  · rename_i hx
    obtain rfl := Option.some.inj h
    have hb := argument_bounds hx.1
    have hr := HyperbolicRounding.sinh_contains (by exact_mod_cast hx.1)
      (by exact_mod_cast hx.2) hb.1 hb.2
    exact scaledInterval_contains hr.1 hr.2
  · cases h

end Bolza.KYFiniteReplay.HyperbolicLookup

#print axioms Bolza.KYFiniteReplay.HyperbolicLookup.cosh_sound
#print axioms Bolza.KYFiniteReplay.HyperbolicLookup.sinh_sound
