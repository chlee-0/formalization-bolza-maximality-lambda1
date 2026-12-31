/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.TrialIntegerEntry
import Bolza.KYFiniteReplay.TrialIntegerPolarization
import Bolza.KYFiniteReplay.TrialIntegerQuantize
import Bolza.KYFiniteReplay.TrialEntryIntervals
import Bolza.KYFiniteReplay.TrialReplay

/-! The rounded integer trial matrix from the stored coefficient rows
and the centering interval at the stored upper endpoint of the area error. -/

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.TrialIntegerMatrix

open Analytic (Basis Block Coefficients lowerEntry)
open Basic (Bits)
open LengthPolarization (polarEval)
open LengthReplayBounds (corner normalized)
open TrialIntegerEntry (even odd)
open TrialIntegerInterval (Interval)
open TrialIntegerPolarization (blockCenter coordinate gridCell numerator point point_coordinate)
open TrialIntegerQuantize (encode)
open TrialIntegerRow (rowSum)
open TrialPolarMatrix (centered)
open TrialReplay (centeringFactor)

/-- Enclose the common centering factor in units of `2^-61`. -/
def centering (pi : Basic.Interval) (U : ℚ) : Interval :=
  encode 60 (TrialEntryIntervals.centering pi U)

theorem centering_contains {pi : Basic.Interval} {U : ℚ} (hPi : pi.contains Real.pi)
    (hArea : U < pi.lo) :
    (centering pi U).Contains ((2 : ℝ) ^ (61 : ℕ) * centeringFactor (U : ℝ)) :=
  TrialIntegerQuantize.encode_contains 60 (TrialEntryIntervals.centering_contains hPi hArea)

private def polarizedRow (d : ℕ) (x y : Fin 3 → ℤ) (R : Fin 10 → Basic.Interval) : Interval :=
  rowSum (List.ofFn (numerator (2 ^ d) x y)) (List.ofFn fun k => encode 49 (R k))

private theorem polarizedRow_contains (d : ℕ) (x y : Fin 3 → ℤ) {R : Fin 10 → Basic.Interval}
    {a : Fin 10 → ℝ} (h : ∀ k, (R k).contains (a k)) :
    (polarizedRow d x y R).Contains
      ((2 : ℝ) ^ (51 + 2 * d) * polarEval a (point (2 ^ d) x) (point (2 ^ d) y)) :=
  TrialIntegerPolarization.contains_dyadicRow d x y
    (fun k => TrialIntegerQuantize.lower 49 (R k)) (fun k => TrialIntegerQuantize.upper 49 (R k)) a
    (fun k => TrialIntegerQuantize.endpoints_ordered 49 (h k))
    (fun k => TrialIntegerQuantize.endpoints_contains 49 (h k))

/-- Assemble the matrix from the stored rows, with one common centering
interval. Mixed parity entries are zero. -/
def matrix (B : Block) (pi : Basic.Interval) (d : ℕ) (x y : Fin 3 → ℤ) :
    Basis → Basis → Interval
  | .inl i, .inl j => even d (centering pi B.U.hi)
      (polarizedRow d x y (B.P (.inl (lowerEntry i j))))
      (polarizedRow d x y (B.H i)) (polarizedRow d x y (B.H j))
  | .inr i, .inr j => odd d (polarizedRow d x y (B.P (.inr (lowerEntry i j))))
  | .inl _, .inr _ | .inr _, .inl _ => (0, 0)

theorem matrix_contains {B : Block} {pi : Basic.Interval} {a : Coefficients}
    (ha : a.enclosed B) (hPi : pi.contains Real.pi) (hArea : B.U.hi < pi.lo)
    (d : ℕ) (x y : Fin 3 → ℤ) (i j : Basis) :
    (matrix B pi d x y i j).Contains ((2 : ℝ) ^ (25 : ℕ) *
      centered a (point (2 ^ d) x) (point (2 ^ d) y) (centeringFactor (B.U.hi : ℝ)) i j) := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      exact TrialIntegerEntry.contains_even d a _ _ _ i j (centering_contains hPi hArea)
        (polarizedRow_contains d x y (ha.1 (.inl (lowerEntry i j))))
        (polarizedRow_contains d x y (ha.2.1 i))
        (polarizedRow_contains d x y (ha.2.1 j))
    | inr j => simp [matrix, TrialPolarMatrix.even_odd, Interval.Contains]
  | inr i =>
    cases j with
    | inl j => simp [matrix, TrialPolarMatrix.odd_even, Interval.Contains]
    | inr j =>
      exact TrialIntegerEntry.contains_odd d a _ _ _ i j
        (polarizedRow_contains d x y (ha.1 (.inr (lowerEntry i j))))

theorem corner_contains {B : Block} {pi : Basic.Interval} {a : Coefficients} {key : Fin 3 → ℤ}
    (hCenter : B.center = blockCenter key) (ha : a.enclosed B) (hPi : pi.contains Real.pi)
    (hArea : B.U.hi < pi.lo) (d : ℕ) (index : Fin 3 → ℕ) (b c : Bits) (i j : Basis) :
    (matrix B pi d (coordinate d index key b) (coordinate d index key c) i j).Contains
      ((2 : ℝ) ^ (25 : ℕ) *
        centered a (fun k => (normalized B (corner (gridCell d index) b) k : ℝ))
          (fun k => (normalized B (corner (gridCell d index) c) k : ℝ))
          (centeringFactor (B.U.hi : ℝ)) i j) := by
  rw [← point_coordinate hCenter d index b, ← point_coordinate hCenter d index c]
  exact matrix_contains ha hPi hArea d _ _ i j

end Bolza.KYFiniteReplay.TrialIntegerMatrix

#print axioms Bolza.KYFiniteReplay.TrialIntegerMatrix.centering_contains
#print axioms Bolza.KYFiniteReplay.TrialIntegerMatrix.matrix_contains
#print axioms Bolza.KYFiniteReplay.TrialIntegerMatrix.corner_contains
