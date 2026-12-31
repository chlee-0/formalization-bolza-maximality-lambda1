/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.TrialIntegerRow
import Bolza.KYFiniteReplay.LengthReplayBounds

/-! Integer corner coordinates and polarized rows for the trial checker.
The constants and row order follow the trial evaluator.
-/

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.TrialIntegerPolarization

open Basic (Bits LengthCell)
open Analytic (Block)
open LengthReplayBounds (corner normalized)
open LengthPolarization (polarEval polarMonomial)
open TrialIntegerInterval (Interval contains_add contains_scale)
open TrialIntegerRow (ofBounds rowSum)
open scoped BigOperators

/-- The source depth is relative to the length block width `13/100`. -/
def gridCell (d : ℕ) (index : Fin 3 → ℕ) : LengthCell :=
  ⟨273 / 100, (13 / 100) / 2 ^ d, index⟩

def blockCenter (key : Fin 3 → ℤ) (i : Fin 3) : ℚ :=
  273 / 100 + (13 / 100) * (key i : ℚ) + 65 / 1000

def coordinate (d : ℕ) (index : Fin 3 → ℕ) (key : Fin 3 → ℤ)
    (b : Bits) (i : Fin 3) : ℤ :=
  2 * ((index i : ℤ) + (if b.bit i then 1 else 0) - key i * 2 ^ d) - 2 ^ d

/-- Interpret a source integer corner on the rational length grid. -/
theorem normalized_corner {B : Block} {key : Fin 3 → ℤ} (h : B.center = blockCenter key)
    (d : ℕ) (index : Fin 3 → ℕ) (b : Bits) (i : Fin 3) :
    normalized B (corner (gridCell d index) b) i =
      (coordinate d index key b i : ℚ) / 2 ^ d := by
  have hD : (2 : ℚ) ^ d ≠ 0 := by positivity
  rw [normalized, h]
  cases hb : b.bit i <;>
    simp [corner, hb, coordinate, LengthCell.lo, LengthCell.hi, gridCell, blockCenter] <;>
    field_simp [hD] <;> ring

private def homogeneous (D : ℤ) (x : Fin 3 → ℤ) : Fin 4 → ℤ :=
  ![D, x 0, x 1, x 2]

private def pairNumerator (D : ℤ) (x y : Fin 3 → ℤ) (i j : Fin 4) : ℤ :=
  homogeneous D x i * homogeneous D y j + homogeneous D y i * homogeneous D x j

/-- Twice the homogeneous products in the analytic order of the ten entries. -/
def numerator (D : ℤ) (x y : Fin 3 → ℤ) (k : Fin 10) : ℤ :=
  match k.val with
  | 0 => pairNumerator D x y 0 0
  | 1 => pairNumerator D x y 0 1
  | 2 => pairNumerator D x y 0 2
  | 3 => pairNumerator D x y 0 3
  | 4 => pairNumerator D x y 1 1
  | 5 => pairNumerator D x y 1 2
  | 6 => pairNumerator D x y 1 3
  | 7 => pairNumerator D x y 2 2
  | 8 => pairNumerator D x y 2 3
  | _ => pairNumerator D x y 3 3

noncomputable def point (D : ℤ) (x : Fin 3 → ℤ) (i : Fin 3) : ℝ :=
  (x i : ℝ) / (D : ℝ)

private noncomputable def homogeneousPoint (D : ℤ) (x : Fin 3 → ℤ) : Fin 4 → ℝ :=
  ![1, point D x 0, point D x 1, point D x 2]

private theorem homogeneous_scale {D : ℤ} (hD : D ≠ 0) (x : Fin 3 → ℤ) (i : Fin 4) :
    (homogeneous D x i : ℝ) = (D : ℝ) * homogeneousPoint D x i := by
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  fin_cases i <;> simp [homogeneous, homogeneousPoint, point, ← mul_div_assoc, mul_div_cancel_left₀, hD']

private theorem pairNumerator_cast {D : ℤ} (hD : D ≠ 0) (x y : Fin 3 → ℤ) (i j : Fin 4) :
    (pairNumerator D x y i j : ℝ) = (2 * (D : ℝ) ^ 2) *
      ((homogeneousPoint D x i * homogeneousPoint D y j +
        homogeneousPoint D y i * homogeneousPoint D x j) / 2) := by
  simp only [pairNumerator, Int.cast_add, Int.cast_mul, homogeneous_scale hD]
  ring

theorem numerator_cast {D : ℤ} (hD : D ≠ 0) (x y : Fin 3 → ℤ) (k : Fin 10) :
    (numerator D x y k : ℝ) =
      (2 * (D : ℝ) ^ 2) * polarMonomial (point D x) (point D y) k := by
  fin_cases k
  · exact pairNumerator_cast hD x y 0 0
  · exact pairNumerator_cast hD x y 0 1
  · exact pairNumerator_cast hD x y 0 2
  · exact pairNumerator_cast hD x y 0 3
  · exact pairNumerator_cast hD x y 1 1
  · exact pairNumerator_cast hD x y 1 2
  · exact pairNumerator_cast hD x y 1 3
  · exact pairNumerator_cast hD x y 2 2
  · exact pairNumerator_cast hD x y 2 3
  · exact pairNumerator_cast hD x y 3 3

private theorem rowSum_ofFn_contains {n : ℕ} (ns : Fin n → ℤ) (ps : Fin n → Interval)
    (xs : Fin n → ℝ) (h : ∀ i, (ps i).Contains (xs i)) :
    (rowSum (List.ofFn ns) (List.ofFn ps)).Contains (∑ i, (ns i : ℝ) * xs i) := by
  induction n with
  | zero => simp [rowSum, Interval.Contains]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, Fin.sum_univ_succ]
    exact contains_add (contains_scale (ns 0) (h 0))
      (ih (fun i => ns i.succ) (fun i => ps i.succ) (fun i => xs i.succ) (fun i => h i.succ))

/-- Enclose the actual polarized length row in the units used by the
integer matrix evaluator. The endpoints are given in units of `2^-49`. -/
theorem contains_dyadicRow (d : ℕ) (x y : Fin 3 → ℤ)
    (lo hi : Fin 10 → ℤ) (a : Fin 10 → ℝ)
    (hOrder : ∀ i, lo i ≤ hi i)
    (h : ∀ i, (lo i : ℝ) / 2 ^ (49 : ℕ) ≤ a i ∧ a i ≤ (hi i : ℝ) / 2 ^ (49 : ℕ)) :
    (rowSum (List.ofFn (numerator (2 ^ d) x y))
      (List.ofFn fun i => ofBounds (lo i) (hi i))).Contains
      ((2 : ℝ) ^ (51 + 2 * d) * polarEval a (point (2 ^ d) x) (point (2 ^ d) y)) := by
  have hEndpoints (i : Fin 10) : (ofBounds (lo i) (hi i)).Contains
      ((2 : ℝ) ^ (50 : ℕ) * a i) := by
    rw [show (2 : ℝ) ^ (50 : ℕ) * a i = 2 * ((2 : ℝ) ^ (49 : ℕ) * a i) by
      rw [show (50 : ℕ) = 49 + 1 by decide, pow_succ]
      ring]
    apply (TrialIntegerRow.ofBounds_contains_iff (hOrder i) _).2
    obtain ⟨hl, hu⟩ := h i
    have hp : (0 : ℝ) < 2 ^ (49 : ℕ) := by positivity
    exact ⟨by simpa only [mul_comm (a i)] using (div_le_iff₀ hp).1 hl,
      by simpa only [mul_comm (a i)] using (le_div_iff₀ hp).1 hu⟩
  have hRow := rowSum_ofFn_contains (numerator (2 ^ d) x y)
    (fun i => ofBounds (lo i) (hi i)) (fun i => (2 : ℝ) ^ (50 : ℕ) * a i) hEndpoints
  have hD : (2 : ℤ) ^ d ≠ 0 := by positivity
  have hScale : (2 : ℝ) ^ (51 + 2 * d) =
      (2 * ((2 : ℝ) ^ d) ^ 2) * (2 : ℝ) ^ (50 : ℕ) := by
    rw [Nat.mul_comm 2 d, pow_add, pow_mul,
      show (51 : ℕ) = 50 + 1 by decide, pow_succ]
    ring
  have hEval : (∑ i, (numerator (2 ^ d) x y i : ℝ) * ((2 : ℝ) ^ (50 : ℕ) * a i)) =
      (2 : ℝ) ^ (51 + 2 * d) * polarEval a (point (2 ^ d) x) (point (2 ^ d) y) := by
    rw [polarEval, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [numerator_cast hD, hScale]
    simp only [Int.cast_pow, Int.cast_ofNat]
    ring
  rw [← hEval]
  exact hRow

theorem point_coordinate {B : Block} {key : Fin 3 → ℤ} (h : B.center = blockCenter key)
    (d : ℕ) (index : Fin 3 → ℕ) (b : Bits) :
    point (2 ^ d) (coordinate d index key b) =
      fun i => (normalized B (corner (gridCell d index) b) i : ℝ) := by
  funext i
  rw [normalized_corner h]
  simp only [point, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat,
    Int.cast_pow, Int.cast_ofNat]

end Bolza.KYFiniteReplay.TrialIntegerPolarization

#print axioms Bolza.KYFiniteReplay.TrialIntegerPolarization.normalized_corner
#print axioms Bolza.KYFiniteReplay.TrialIntegerPolarization.point_coordinate
#print axioms Bolza.KYFiniteReplay.TrialIntegerPolarization.numerator_cast
#print axioms Bolza.KYFiniteReplay.TrialIntegerPolarization.contains_dyadicRow
