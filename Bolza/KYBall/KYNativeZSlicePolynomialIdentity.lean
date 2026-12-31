/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonResidualTrial
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.IntervalCases

/-! The coefficient computation in `KYNativeZSliceArithmetic.recentered` preserves
the octagon trial on complex arguments. The proof only uses the array construction,
so it can be checked independently of the arithmetic comparison theorems. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZSlicePolynomialIdentity

open Finset
open scoped BigOperators

/-- Evaluate a coefficient array in ascending powers of the two arguments. -/
def eval (table : Array (Array ℚ)) (y w : ℂ) : ℂ :=
  ∑ j ∈ range table.size,
    let row := table[j]?.getD #[]
    (∑ i ∈ range row.size, ((row[i]?.getD 0 : ℚ) : ℂ) * y ^ i) * w ^ j

private def guardedFold (n : ℕ) (p : ℕ → Prop) [DecidablePred p] (a : ℕ → ℚ) : ℚ :=
  (List.range n).foldl (fun total k => if p k then total + a k else total) 0

private theorem guardedFold_eq_sum (n : ℕ) (p : ℕ → Prop) [DecidablePred p] (a : ℕ → ℚ) :
    guardedFold n p a = ∑ k ∈ range n, if p k then a k else 0 := by
  induction n with
  | zero => simp [guardedFold]
  | succ n ih =>
      unfold guardedFold at ih ⊢
      rw [List.range_succ, List.foldl_append, sum_range_succ]
      simp only [List.foldl_cons, List.foldl_nil, ih]
      by_cases hk : p n <;> simp [hk]

private theorem eval_guardedFold (p : ℕ → ℕ → Prop) [∀ i k, Decidable (p i k)]
    (a : ℕ → ℕ → ℚ) (m n : ℕ) (x : ℂ) :
    (∑ i ∈ range m, (guardedFold n (p i) (a i) : ℂ) * x ^ i) =
      ∑ k ∈ range n, ∑ i ∈ range m, if p i k then (a i k : ℂ) * x ^ i else 0 := by
  rw [sum_comm (s := range n) (t := range m)]
  apply sum_congr rfl
  intro i _
  rw [guardedFold_eq_sum, Rat.cast_sum, sum_mul]
  apply sum_congr rfl
  intro k _
  by_cases h : p i k <;> simp [h]

private def translated (n : ℕ) (a : ℕ → ℚ) (d : ℚ) (i : ℕ) : ℚ :=
  guardedFold n (fun k => i ≤ k) (fun k => a k * (Nat.choose k i : ℚ) * d ^ (k - i))

private theorem eval_translated (n : ℕ) (a : ℕ → ℚ) (d : ℚ) (y : ℂ) :
    (∑ i ∈ range n, (translated n a d i : ℂ) * y ^ i) =
      ∑ k ∈ range n, (a k : ℂ) * (y + (d : ℂ)) ^ k := by
  simp only [translated]
  rw [eval_guardedFold (fun i k => i ≤ k)
    (fun i k => a k * (Nat.choose k i : ℚ) * d ^ (k - i))]
  apply sum_congr rfl
  intro k hk
  have hsub : range (k + 1) ⊆ range n := by
    intro i hi
    simp only [mem_range] at hi hk ⊢
    omega
  have hzero (i : ℕ) (_ : i ∈ range n) (hi : i ∉ range (k + 1)) :
      (if i ≤ k then ((a k * (Nat.choose k i : ℚ) * d ^ (k - i) : ℚ) : ℂ) * y ^ i else 0) =
        0 := by
    simp only [mem_range] at hi
    rw [ite_eq_right (by omega)]
  rw [← sum_subset hsub hzero, add_pow, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hik : i ≤ k := by simpa only [mem_range, Nat.lt_succ_iff] using hi
  simp only [ite_eq_left hik, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow]
  ring

private def tableOf (m : ℕ) (width : ℕ → ℕ) (a : ℕ → ℕ → ℚ) : Array (Array ℚ) :=
  ((List.range m).map fun j => ((List.range (width j)).map (a j)).toArray).toArray

private theorem indexed_getD {α : Type} (n i : ℕ) (f : ℕ → α) (default : α) (hi : i < n) :
    (((List.range n).map f).toArray[i]?).getD default = f i := by
  simp [List.getElem?_toArray, List.getElem?_map, List.getElem?_range hi]

private theorem eval_tableOf (m : ℕ) (width : ℕ → ℕ) (a : ℕ → ℕ → ℚ) (y w : ℂ) :
    eval (tableOf m width a) y w =
      ∑ j ∈ range m, (∑ i ∈ range (width j), (a j i : ℂ) * y ^ i) * w ^ j := by
  simp only [eval, tableOf, List.size_toArray, List.length_map, List.length_range]
  apply sum_congr rfl
  intro j hj
  rw [indexed_getD _ _ _ _ (mem_range.mp hj)]
  simp only [List.size_toArray, List.length_map, List.length_range]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [indexed_getD _ _ _ _ (mem_range.mp hi)]

private theorem eval_translated_table (m : ℕ) (width : ℕ → ℕ) (a : ℕ → ℕ → ℚ)
    (d scale : ℚ) (y w : ℂ) :
    eval (tableOf m width (fun j i => translated (width j) (a j) d i / scale)) y w =
      (∑ j ∈ range m, (∑ i ∈ range (width j), (a j i : ℂ) * (y + (d : ℂ)) ^ i) * w ^ j) /
        (scale : ℂ) := by
  rw [eval_tableOf]
  simp_rw [Rat.cast_div, div_mul_eq_mul_div, ← sum_div, eval_translated]
  conv_rhs => rw [sum_div]
  exact sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _

private theorem eval_shifted (a : ℕ → ℂ) (x : ℂ) (n m k : ℕ) (hlen : k + n ≤ m)
    (hzero : ∀ i, n ≤ i → a i = 0) :
    (∑ i ∈ range m, if k ≤ i then a (i - k) * x ^ i else 0) =
      x ^ k * ∑ i ∈ range n, a i * x ^ i := by
  have hsub : range (k + n) ⊆ range m := by
    intro i hi
    simp only [mem_range] at hi ⊢
    omega
  have htail (i : ℕ) (_ : i ∈ range m) (hi : i ∉ range (k + n)) :
      (if k ≤ i then a (i - k) * x ^ i else 0) = 0 := by
    simp only [mem_range] at hi
    rw [ite_eq_left (by omega), hzero _ (by omega), zero_mul]
  have hhead : (∑ i ∈ range k, if k ≤ i then a (i - k) * x ^ i else 0) = 0 := by
    apply sum_eq_zero
    intro i hi
    exact ite_eq_right (Nat.not_le_of_lt (mem_range.mp hi))
  rw [← sum_subset hsub htail, sum_range_add, hhead, zero_add, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [ite_eq_left (by omega), show k + i - k = i by omega, pow_add]
  ring

private def width (j : ℕ) : ℕ := if j = 0 then 30 else 31 - 4 * j

private def oldRow (j : ℕ) : Array ℤ := OctagonResidualTrial.coefficients[j]?.getD #[]

private def oldCoeff (j i : ℕ) : ℚ := ((oldRow j)[i]?.getD 0 : ℤ)

private def prevCoeff (j i : ℕ) : ℚ :=
  (((if j = 0 then #[] else oldRow (j - 1))[i]?.getD 0 : ℤ) : ℚ)

private def side (k : ℕ) : ℚ := (#[98 / 125, -77 / 25, 16 / 5, -1] : Array ℚ)[k]?.getD 0

private def sideCoeff (j i : ℕ) : ℚ :=
  guardedFold 4 (fun k => k ≤ i) (fun k => side k * oldCoeff j (i - k))

private def original (j i : ℕ) : ℚ :=
  prevCoeff j i + sideCoeff j i

private def sourceRow (j : ℕ) (x : ℂ) : ℂ :=
  ∑ i ∈ range (27 - 4 * j), (oldCoeff j i : ℂ) * x ^ i

private theorem oldRow_size (j : ℕ) (hj : j < 8) : (oldRow j).size = 27 - 4 * j := by
  interval_cases j <;> rfl

private theorem eval_side_row (j : ℕ) (hj : j < 8) (x : ℂ) :
    (∑ i ∈ range (width j), (sideCoeff j i : ℂ) * x ^ i) =
      (∑ k ∈ range 4, (side k : ℂ) * x ^ k) * sourceRow j x := by
  unfold sideCoeff
  rw [eval_guardedFold (fun i k => k ≤ i) (fun i k => side k * oldCoeff j (i - k)), sum_mul]
  apply sum_congr rfl
  intro k hk
  have hk' : k < 4 := mem_range.mp hk
  have hlen : k + (27 - 4 * j) ≤ width j := by
    unfold width
    split <;> omega
  have hzero (i : ℕ) (hi : 27 - 4 * j ≤ i) : (oldCoeff j i : ℂ) = 0 := by
    have hout : (oldRow j).size ≤ i := by simpa only [oldRow_size j hj] using hi
    simp only [oldCoeff, Array.getElem?_eq_none hout, Option.getD, Int.cast_zero, Rat.cast_zero]
  have hshift := eval_shifted (fun i => (oldCoeff j i : ℂ)) x (27 - 4 * j) (width j) k hlen hzero
  rw [mul_assoc, sourceRow, ← hshift, mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : k ≤ i <;> simp [h, Rat.cast_mul, mul_assoc]

private theorem prevCoeff_zero (i : ℕ) : prevCoeff 0 i = 0 := by
  change (((#[] : Array ℤ)[i]?.getD 0 : ℤ) : ℚ) = 0
  simp only [Array.getElem?_empty, Option.getD, Int.cast_zero]

private theorem prevCoeff_succ (j i : ℕ) : prevCoeff (j + 1) i = oldCoeff j i := by
  unfold prevCoeff oldCoeff
  rw [ite_eq_right (show j + 1 ≠ 0 by omega), Nat.add_sub_cancel]

private theorem eval_prev_row_zero (x : ℂ) :
    (∑ i ∈ range (width 0), (prevCoeff 0 i : ℂ) * x ^ i) = 0 := by
  simp only [prevCoeff_zero, Rat.cast_zero, zero_mul, sum_const_zero]

private theorem eval_prev_row_succ (j : ℕ) (x : ℂ) :
    (∑ i ∈ range (width (j + 1)), (prevCoeff (j + 1) i : ℂ) * x ^ i) = sourceRow j x := by
  have hw : width (j + 1) = 27 - 4 * j := by
    rw [width, ite_eq_right (by omega)]
    omega
  simp only [hw, prevCoeff_succ, sourceRow]

private theorem eval_prev (x w : ℂ) :
    (∑ j ∈ range 8, (∑ i ∈ range (width j), (prevCoeff j i : ℂ) * x ^ i) * w ^ j) =
      w * ∑ j ∈ range 7, sourceRow j x * w ^ j := by
  rw [sum_range_succ' _ 7, eval_prev_row_zero, zero_mul, add_zero, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [eval_prev_row_succ, pow_succ]
  ac_rfl

private theorem eval_side (x w : ℂ) :
    (∑ j ∈ range 8, ((∑ k ∈ range 4, (side k : ℂ) * x ^ k) * sourceRow j x) * w ^ j) =
      (∑ k ∈ range 4, (side k : ℂ) * x ^ k) * ∑ j ∈ range 7, sourceRow j x * w ^ j := by
  rw [sum_range_succ _ 7]
  have hlast : sourceRow 7 x = 0 := by simp [sourceRow]
  simp only [hlast, mul_zero, zero_mul, add_zero, mul_sum, mul_assoc]

private theorem eval_original_row (j : ℕ) (hj : j < 8) (x : ℂ) :
    (∑ i ∈ range (width j), (original j i : ℂ) * x ^ i) =
      (∑ i ∈ range (width j), (prevCoeff j i : ℂ) * x ^ i) +
        (∑ k ∈ range 4, (side k : ℂ) * x ^ k) * sourceRow j x := by
  simp only [original, Rat.cast_add, add_mul, sum_add_distrib, eval_side_row j hj]

private theorem eval_original (x w : ℂ) :
    (∑ j ∈ range 8, (∑ i ∈ range (width j), (original j i : ℂ) * x ^ i) * w ^ j) =
      ((∑ k ∈ range 4, (side k : ℂ) * x ^ k) + w) *
        ∑ j ∈ range 7, sourceRow j x * w ^ j := by
  calc
    _ = ∑ j ∈ range 8, ((∑ i ∈ range (width j), (prevCoeff j i : ℂ) * x ^ i) +
        (∑ k ∈ range 4, (side k : ℂ) * x ^ k) * sourceRow j x) * w ^ j := by
      apply sum_congr rfl
      intro j hj
      rw [eval_original_row j (mem_range.mp hj)]
    _ = _ := by
      simp only [add_mul, sum_add_distrib, eval_prev, eval_side, add_comm]

private theorem sideFactor_at (s : ℂ) :
    (∑ k ∈ range 4, (side k : ℂ) * (s - 3 / 5) ^ k) = (1 - s) * (2 - s) ^ 2 := by
  rw [sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_one]
  rw [show side 0 = 98 / 125 from rfl, show side 1 = -77 / 25 from rfl,
    show side 2 = 16 / 5 from rfl, show side 3 = -1 from rfl]
  push_cast
  ring

/-- The left side unfolds `recentered`. The right side is the
definition of `polynomialC`. In particular the same identity applies
to the horizontal centre `17 / 20` and the vertical centre `2 / 5`. -/
theorem eval_recentered (centre : ℚ) (s w : ℂ) :
    let old := OctagonResidualTrial.coefficients
    let side : Array ℚ := #[98 / 125, -77 / 25, 16 / 5, -1]
    let original := fun j i : ℕ =>
      let row := old[j]?.getD #[]
      let prev := if j = 0 then #[] else old[j - 1]?.getD #[]
      ((prev[i]?.getD 0 : ℤ) : ℚ) +
        (List.range 4).foldl (fun total k =>
          if k ≤ i then total + side[k]?.getD 0 * ((row[i - k]?.getD 0 : ℤ) : ℚ)
          else total) 0
    let table := ((List.range 8).map fun j =>
      ((List.range (if j = 0 then 30 else 31 - 4 * j)).map fun i =>
        ((List.range (if j = 0 then 30 else 31 - 4 * j)).foldl (fun total k =>
          if i ≤ k then
            total + original j k * (Nat.choose k i : ℚ) * (centre - 3 / 5) ^ (k - i)
          else total) 0) / 4000000000).toArray).toArray
    eval table (s - (centre : ℂ)) w =
      ((1 - s) * (2 - s) ^ 2 + w) / 4000000000 *
        ∑ j ∈ range 7, ∑ i ∈ range (27 - 4 * j),
          (((old[j]?.getD #[])[i]?.getD 0 : ℤ) : ℂ) * (s - 3 / 5) ^ i * w ^ j := by
  change eval (tableOf 8 width (fun j i =>
    translated (width j) (original j) (centre - 3 / 5) i / 4000000000))
      (s - (centre : ℂ)) w = _
  rw [eval_translated_table]
  have hshift : s - (centre : ℂ) + ((centre - 3 / 5 : ℚ) : ℂ) = s - 3 / 5 := by
    push_cast
    ring
  rw [hshift, eval_original, sideFactor_at]
  simp only [sourceRow, oldCoeff, oldRow, Rat.cast_intCast, Rat.cast_ofNat, sum_mul]
  ring

/-- On real arguments the same computed array evaluates to the original trial polynomial. -/
theorem eval_recentered_real (centre : ℚ) (s w : ℝ) :
    eval (tableOf 8 width (fun j i =>
      translated (width j) (original j) (centre - 3 / 5) i / 4000000000))
      ((s : ℂ) - (centre : ℂ)) (w : ℂ) = (OctagonResidualTrial.polynomial s w : ℂ) := by
  refine (eval_recentered centre (s : ℂ) (w : ℂ)).trans ?_
  unfold OctagonResidualTrial.polynomial OctagonResidualTrial.sideFactor
  push_cast <;> rfl

end Bolza.KYBall.KYNativeZSlicePolynomialIdentity
