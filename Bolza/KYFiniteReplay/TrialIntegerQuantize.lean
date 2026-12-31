/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.TrialIntegerRow
import Bolza.KYFiniteReplay.Basic

/-! Convert rational interval endpoints to dyadic integer bounds, then
to the midpoint-radius units of the trial evaluator. -/

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.TrialIntegerQuantize

open TrialIntegerRow (ofBounds)
open TrialIntegerInterval (Interval)

def lower (bits : ℕ) (I : Basic.Interval) : ℤ := ⌊I.lo * 2 ^ bits⌋

def upper (bits : ℕ) (I : Basic.Interval) : ℤ := ⌈I.hi * 2 ^ bits⌉

def encode (bits : ℕ) (I : Basic.Interval) : Interval :=
  ofBounds (lower bits I) (upper bits I)

theorem endpoints_contains (bits : ℕ) {I : Basic.Interval} {v : ℝ}
    (h : I.contains v) :
    (lower bits I : ℝ) / 2 ^ bits ≤ v ∧ v ≤ (upper bits I : ℝ) / 2 ^ bits := by
  have hPosQ : (0 : ℚ) < 2 ^ bits := by positivity
  have hLo : (lower bits I : ℚ) / 2 ^ bits ≤ I.lo :=
    (div_le_iff₀ hPosQ).2 (Int.floor_le (I.lo * 2 ^ bits))
  have hHi : I.hi ≤ (upper bits I : ℚ) / 2 ^ bits :=
    (le_div_iff₀ hPosQ).2 (Int.le_ceil (I.hi * 2 ^ bits))
  exact ⟨(by exact_mod_cast hLo : (lower bits I : ℝ) / 2 ^ bits ≤ (I.lo : ℝ)).trans h.1,
    h.2.trans (by exact_mod_cast hHi : (I.hi : ℝ) ≤ (upper bits I : ℝ) / 2 ^ bits)⟩

theorem endpoints_ordered (bits : ℕ) {I : Basic.Interval} {v : ℝ}
    (h : I.contains v) : lower bits I ≤ upper bits I := by
  have hPos : (0 : ℝ) < 2 ^ bits := by positivity
  obtain ⟨hLo, hHi⟩ := endpoints_contains bits h
  have hReal : (lower bits I : ℝ) ≤ (upper bits I : ℝ) :=
    ((div_le_iff₀ hPos).1 hLo).trans ((le_div_iff₀ hPos).1 hHi)
  exact_mod_cast hReal

theorem encode_contains (bits : ℕ) {I : Basic.Interval} {v : ℝ}
    (h : I.contains v) : (encode bits I).Contains ((2 : ℝ) ^ (bits + 1) * v) := by
  have hPos : (0 : ℝ) < 2 ^ bits := by positivity
  obtain ⟨hLo, hHi⟩ := endpoints_contains bits h
  have hCentered := (TrialIntegerRow.ofBounds_contains_iff (endpoints_ordered bits h)
    ((2 : ℝ) ^ bits * v)).2
    ⟨by simpa only [mul_comm v] using (div_le_iff₀ hPos).1 hLo,
      by simpa only [mul_comm v] using (le_div_iff₀ hPos).1 hHi⟩
  rw [show (2 : ℝ) ^ (bits + 1) * v = 2 * ((2 : ℝ) ^ bits * v) by rw [pow_succ]; ring]
  exact hCentered

end Bolza.KYFiniteReplay.TrialIntegerQuantize

#print axioms Bolza.KYFiniteReplay.TrialIntegerQuantize.encode_contains
