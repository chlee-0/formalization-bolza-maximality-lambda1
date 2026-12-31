/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.PhaseTriangleIntervals
import Bolza.KYFiniteReplay.TrialIntegerQuantize

/-! Round the directed phase triangle to the `2^-31` units used by
the grouped integer weights. The cutoff exports index the phases by
integer multiples of `1/4096` of a turn of angle pi. -/

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.TrialIntegerPhaseVertices

open TrialIntegerInterval (Interval)
open TrialIntegerQuantize (encode encode_contains)

private def encodedTriangle (L R : Basic.Interval × Basic.Interval) (j : Fin 3) :
    Interval × Interval :=
  let p := PhaseTriangleIntervals.triangle L.1 L.2 R.1 R.2 j
  (encode 30 p.1, encode 30 p.2)

def lookup (lo hi : ℤ) : Option (Fin 3 → Interval × Interval) := do
  let L ← PhaseGrid.phase lo
  let R ← PhaseGrid.phase hi
  pure (encodedTriangle L R)

theorem lookup_contains {lo hi : ℤ} {p : Fin 3 → Interval × Interval}
    (h : lookup lo hi = some p) (hOrder : lo ≤ hi) (hWidth : hi - lo ≤ 2048) (j : Fin 3) :
    let v := PhaseTriangle.vertex (Real.pi * (lo : ℝ) / 4096) (Real.pi * (hi : ℝ) / 4096) j
    (p j).1.Contains ((2 : ℝ) ^ (31 : ℕ) * v.1) ∧
      (p j).2.Contains ((2 : ℝ) ^ (31 : ℕ) * v.2) := by
  cases hL : PhaseGrid.phase lo with
  | none => simp [lookup, hL] at h
  | some L =>
    cases hR : PhaseGrid.phase hi with
    | none => simp [lookup, hL, hR] at h
    | some R =>
      have hp : encodedTriangle L R = p := by simpa [lookup, hL, hR] using h
      subst p
      obtain ⟨hC, hS⟩ := PhaseGrid.phase_sound hL
      obtain ⟨hD, hT⟩ := PhaseGrid.phase_sound hR
      have hOrderR : (lo : ℝ) ≤ hi := by exact_mod_cast hOrder
      have hWidthR : (hi : ℝ) - lo ≤ 2048 := by exact_mod_cast hWidth
      have ha := mul_le_mul_of_nonneg_left hOrderR Real.pi_pos.le
      have hw := mul_le_mul_of_nonneg_left hWidthR Real.pi_pos.le
      have hv := PhaseTriangleIntervals.contains_vertex (by linarith only [ha])
        (by linarith only [hw]) hC hS hD hT j
      exact ⟨encode_contains 30 hv.1, encode_contains 30 hv.2⟩

/-- The common twist interval of the first stored order-22 trial leaf
has all three directed phase vertices available. -/
theorem visit5_lookup : (lookup 1077 1562).isSome = true := by decide +kernel

end Bolza.KYFiniteReplay.TrialIntegerPhaseVertices

#print axioms Bolza.KYFiniteReplay.TrialIntegerPhaseVertices.lookup_contains
#print axioms Bolza.KYFiniteReplay.TrialIntegerPhaseVertices.visit5_lookup
