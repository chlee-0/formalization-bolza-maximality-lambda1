/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.PhaseRounding
import Bolza.KYFiniteReplay.ScalarLiterals
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.PhaseLookup

open Basic (Interval)
open HyperbolicRounding (scale)
open PhaseRounding (phaseBounds)
open ScalarConstants (piInterval pi_contains)

private def lowerArgument (m : ℕ) : ℚ :=
  scale * (piInterval.lo * (m : ℚ) / 4096)

private def upperArgument (m : ℕ) : ℚ :=
  scale * (piInterval.hi * (m : ℚ) / 4096)

private def xl (m : ℕ) : ℕ := (⌊lowerArgument m⌋ : ℤ).toNat
private def xh (m : ℕ) : ℕ := (⌈upperArgument m⌉ : ℤ).toNat

private theorem argument_bounds (m : ℕ) :
    (xl m : ℝ) ≤ scale * (Real.pi * (m : ℝ) / 4096) ∧
      scale * (Real.pi * (m : ℝ) / 4096) ≤ (xh m : ℝ) := by
  have hlPi : 0 ≤ piInterval.lo := by norm_num [piInterval]
  have huPi : 0 ≤ piInterval.hi := by norm_num [piInterval]
  have hl0 : 0 ≤ lowerArgument m := by unfold lowerArgument; positivity
  have hu0 : 0 ≤ upperArgument m := by unfold upperArgument; positivity
  have hxl : (xl m : ℚ) ≤ lowerArgument m := by
    have h : (xl m : ℤ) = ⌊lowerArgument m⌋ :=
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr hl0)
    convert Int.floor_le (lowerArgument m) using 1
    exact_mod_cast h
  have hxh : upperArgument m ≤ (xh m : ℚ) := by
    have hc : 0 ≤ (⌈upperArgument m⌉ : ℤ) := by
      exact_mod_cast hu0.trans (Int.le_ceil (upperArgument m))
    have h : (xh m : ℤ) = ⌈upperArgument m⌉ := Int.toNat_of_nonneg hc
    convert Int.le_ceil (upperArgument m) using 1
    exact_mod_cast h
  have hl : (xl m : ℝ) ≤ scale * ((piInterval.lo : ℝ) * (m : ℝ) / 4096) := by
    have h : ((xl m : ℚ) : ℝ) ≤ (lowerArgument m : ℝ) := Rat.cast_le.mpr hxl
    simpa only [lowerArgument, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using h
  have hu : scale * ((piInterval.hi : ℝ) * (m : ℝ) / 4096) ≤ (xh m : ℝ) := by
    have h : (upperArgument m : ℝ) ≤ ((xh m : ℚ) : ℝ) := Rat.cast_le.mpr hxh
    simpa only [upperArgument, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using h
  have hs : 0 ≤ (scale : ℝ) := Nat.cast_nonneg _
  exact ⟨hl.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right pi_contains.1 (Nat.cast_nonneg m))
        (by norm_num)) hs),
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right pi_contains.2 (Nat.cast_nonneg m))
        (by norm_num)) hs).trans hu⟩

private def scaledInterval (b : ℤ × ℤ) : Interval :=
  ⟨(b.1 : ℚ) / scale, (b.2 : ℚ) / scale⟩

private theorem scaledInterval_contains {b : ℤ × ℤ} {y : ℝ}
    (hl : (b.1 : ℝ) ≤ scale * y) (hu : scale * y ≤ (b.2 : ℝ)) :
    (scaledInterval b).contains y := by
  have hs : 0 < (scale : ℝ) := by norm_num [scale]
  change (((b.1 : ℚ) / scale : ℚ) : ℝ) ≤ y ∧ y ≤ (((b.2 : ℚ) / scale : ℚ) : ℝ)
  push_cast
  exact ⟨(div_le_iff₀ hs).2 (by rwa [mul_comm]),
    (le_div_iff₀ hs).2 (by rwa [mul_comm])⟩

/-- Phase intervals in the source evaluator's units, before optional
outward reduction of precision for the leaf evaluator. -/
def positive (m : ℕ) : Option (Interval × Interval) :=
  if m ≤ 4096 then
    some (scaledInterval (phaseBounds (xl m) (xh m) 31 0),
      scaledInterval (phaseBounds (xl m) (xh m) 30 1))
  else none

theorem positive_sound {m : ℕ} {C S : Interval} (h : positive m = some (C, S)) :
    C.contains (Real.cos (Real.pi * (m : ℝ) / 4096)) ∧
      S.contains (Real.sin (Real.pi * (m : ℝ) / 4096)) := by
  unfold positive at h
  split at h
  · rename_i hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    have hx : 0 ≤ Real.pi * (m : ℝ) / 4096 := by positivity
    have hmR : (m : ℝ) ≤ 4096 := by exact_mod_cast hm
    have h4 : Real.pi * (m : ℝ) / 4096 ≤ 4 := by
      have hb := mul_le_mul_of_nonneg_left hmR Real.pi_pos.le
      apply (div_le_iff₀ (by norm_num)).2
      linarith only [hb, Real.pi_lt_d20]
    have ha := argument_bounds m
    have hc := PhaseRounding.cos_contains hx h4 ha.1 ha.2
    have hs := PhaseRounding.sin_contains hx h4 ha.1 ha.2
    exact ⟨scaledInterval_contains hc.1 hc.2, scaledInterval_contains hs.1 hs.2⟩
  · cases h

private def reflect (I : Interval) : Interval := ⟨-I.hi, -I.lo⟩

private theorem reflect_sound {I : Interval} {x : ℝ} (h : I.contains x) :
    (reflect I).contains (-x) := by
  change ((-I.hi : ℚ) : ℝ) ≤ -x ∧ -x ≤ ((-I.lo : ℚ) : ℝ)
  push_cast
  exact ⟨neg_le_neg h.2, neg_le_neg h.1⟩

def phase : ℤ → Option (Interval × Interval)
  | .ofNat m => positive m
  | .negSucc m => (positive (m + 1)).map (fun (C, S) => (C, reflect S))

theorem phase_sound {k : ℤ} {C S : Interval} (h : phase k = some (C, S)) :
    C.contains (Real.cos (Real.pi * (k : ℝ) / 4096)) ∧
      S.contains (Real.sin (Real.pi * (k : ℝ) / 4096)) := by
  cases k with
  | ofNat m =>
      change C.contains (Real.cos (Real.pi * (m : ℝ) / 4096)) ∧
        S.contains (Real.sin (Real.pi * (m : ℝ) / 4096))
      exact positive_sound (show positive m = _ from h)
  | negSucc m =>
      change (positive (m + 1)).map (fun (C, S) => (C, reflect S)) = some (C, S) at h
      cases hp : positive (m + 1) with
      | none => simp [hp] at h
      | some CS =>
          obtain ⟨Cp, Sp⟩ := CS
          have he : (Cp, reflect Sp) = (C, S) := Option.some.inj (by simpa only [hp, Option.map_some] using h)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          have hx : Real.pi * ((Int.negSucc m : ℤ) : ℝ) / 4096 =
              -(Real.pi * ((m + 1 : ℕ) : ℝ) / 4096) := by
            simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one, mul_neg, neg_div]
          rw [hx, Real.cos_neg, Real.sin_neg]
          exact ⟨(positive_sound hp).1, reflect_sound (positive_sound hp).2⟩

end Bolza.KYFiniteReplay.PhaseLookup

#print axioms Bolza.KYFiniteReplay.PhaseLookup.positive_sound
#print axioms Bolza.KYFiniteReplay.PhaseLookup.phase_sound
