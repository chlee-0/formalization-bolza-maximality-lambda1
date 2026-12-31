/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Bolza.KYBall.AreaResponseVarianceAlgebra

open scoped BigOperators

abbrev Triple := Fin 3 → ℝ

def dot (x y : Triple) : ℝ := ∑ i, x i * y i

def sq (x : Triple) : ℝ := ∑ i, x i ^ 2

def cross (x y : Triple) : Triple :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

private theorem cross_zero (x y : Triple) : cross x y 0 = x 1 * y 2 - x 2 * y 1 := rfl

private theorem cross_one (x y : Triple) : cross x y 1 = x 2 * y 0 - x 0 * y 2 := rfl

private theorem cross_two (x y : Triple) : cross x y 2 = x 0 * y 1 - x 1 * y 0 := rfl

def kernel (x y : Triple) (i j : Fin 3) : ℝ :=
  (if i = j then sq x + sq y else 0) - x i * x j - y i * y j

def kernelApply (x y n : Triple) : Triple := fun i => dot (kernel x y i) n

theorem sq_nonneg (x : Triple) : 0 ≤ sq x :=
  Finset.sum_nonneg fun i _ => _root_.sq_nonneg (x i)

theorem dot_sq_le (x y : Triple) : dot x y ^ 2 ≤ sq x * sq y := by
  have hab : sq x * sq y - dot x y ^ 2 = sq (cross x y) := by
    simp only [sq, dot, Fin.sum_univ_three, cross_zero, cross_one, cross_two]
    ring
  linarith only [hab, sq_nonneg (cross x y)]

theorem cross_sq_le (x y : Triple) : sq (cross x y) ≤ (sq x + sq y) ^ 2 / 4 := by
  have h : (sq x + sq y) ^ 2 - 4 * sq (cross x y) =
      (sq x - sq y) ^ 2 + 4 * dot x y ^ 2 := by
    simp only [sq, dot, Fin.sum_univ_three, cross_zero, cross_one, cross_two]
    ring
  linarith only [h, _root_.sq_nonneg (sq x - sq y), _root_.sq_nonneg (dot x y)]

theorem kernel_sq (x y : Triple) :
    (∑ i, sq (kernel x y i)) = 2 * ((sq x + sq y) ^ 2 - sq (cross x y)) := by
  simp only [sq, Fin.sum_univ_three, kernel, cross_zero, cross_one, cross_two]
  norm_num [Fin.ext_iff] <;> ring

private theorem kernel_row (x y n : Triple) (i : Fin 3) :
    kernelApply x y n i = (sq x + sq y) * n i - x i * dot x n - y i * dot y n := by
  simp only [kernelApply, dot, kernel, sub_mul, Finset.sum_sub_distrib, mul_assoc,
    ← Finset.mul_sum, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem kernel_quad (x y n : Triple) (hn : sq n = 1) :
    dot n (kernelApply x y n) = sq x + sq y - dot x n ^ 2 - dot y n ^ 2 := by
  have he : dot n (kernelApply x y n) =
      (sq x + sq y) * sq n - dot x n ^ 2 - dot y n ^ 2 := by
    calc
      _ = ∑ i, (((sq x + sq y) * n i) * n i - (x i * n i) * dot x n -
          (y i * n i) * dot y n) := by
        change (∑ i, n i * kernelApply x y n i) = _
        apply Finset.sum_congr rfl
        intro i _
        rw [kernel_row x y n i]
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        simp only [mul_assoc, ← Finset.mul_sum, ← pow_two]
        change (sq x + sq y) * sq n - dot x n * dot x n - dot y n * dot y n = _
        ring
  rw [he, hn, mul_one]

theorem projected_gram_det (x y n : Triple) (hn : sq n = 1) :
    (sq x - dot x n ^ 2) * (sq y - dot y n ^ 2) -
      (dot x y - dot x n * dot y n) ^ 2 = dot n (cross x y) ^ 2 := by
  simp only [sq, dot, Fin.sum_univ_three, cross_zero, cross_one, cross_two] at hn ⊢
  linear_combination
    -((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) -
      (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ^ 2) * hn

end Bolza.KYBall.AreaResponseVarianceAlgebra
