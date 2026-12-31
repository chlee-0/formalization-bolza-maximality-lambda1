/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.BolzaTriangleGeometryInvariant
public import Bolza.GlobalCycle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Homogeneous identities for the face invariant under the native three-cycle. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.NativeDeckLiftCycleAlgebra

open Complex
open GlobalCycle (n d)
open ThinPartVertexDensityFactor (A E)
open ThinPartOctahedralRamification (D)

theorem cycle_n_mul_d (z : ℂ) : n false z * d false z = -(z ^ 2 + 1) := by
  simp only [n, d, Bool.false_eq_true, ↓reduceIte]
  linear_combination I_sq

theorem cycle_n_sq_add_d_sq (z : ℂ) : (n false z) ^ 2 + (d false z) ^ 2 = 2 * (z ^ 2 - 1) := by
  simp only [n, d, Bool.false_eq_true, ↓reduceIte]
  linear_combination 2 * I_sq

theorem cycle_n_four_sub_d_four (z : ℂ) :
    (n false z) ^ 4 - (d false z) ^ 4 = (-8 * I) * z * (z ^ 2 - 1) := by
  calc
    _ = (n false z - d false z) * (n false z + d false z) *
        ((n false z) ^ 2 + (d false z) ^ 2) := by ring
    _ = _ := by rw [cycle_n_sq_add_d_sq]; simp only [n, d, Bool.false_eq_true, ↓reduceIte]; ring

theorem cycle_numerator (z : ℂ) :
    (n false z) ^ 8 + 14 * (n false z) ^ 4 * (d false z) ^ 4 + (d false z) ^ 8 = 16 * A z := by
  calc
    _ = (((n false z) ^ 2 + (d false z) ^ 2) ^ 2 - 2 * (n false z * d false z) ^ 2) ^ 2 +
        12 * (n false z * d false z) ^ 4 := by ring
    _ = _ := by rw [cycle_n_sq_add_d_sq, cycle_n_mul_d]; unfold A; ring

theorem cycle_denominator (z : ℂ) :
    108 * ((n false z) ^ 4 - (d false z) ^ 4) ^ 4 * (n false z * d false z) ^ 4 =
      4096 * D z := by
  have hi : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, I_sq]; norm_num
  have hc : (-8 * I : ℂ) ^ 4 = 4096 := by rw [mul_pow, hi]; norm_num
  rw [cycle_n_four_sub_d_four, cycle_n_mul_d, mul_pow, mul_pow, hc]
  unfold D E
  ring

theorem cycle_A (z : ℂ) (hd : d false z ≠ 0) :
    A (n false z / d false z) = 16 * A z / (d false z) ^ 8 := by
  rw [← cycle_numerator]
  generalize n false z = u
  generalize d false z = v at hd ⊢
  unfold A
  field_simp [hd] <;> ring

theorem cycle_D (z : ℂ) (hd : d false z ≠ 0) :
    D (n false z / d false z) = 4096 * D z / (d false z) ^ 24 := by
  rw [← cycle_denominator]
  generalize n false z = u
  generalize d false z = v at hd ⊢
  unfold D E
  field_simp [hd] <;> ring

end Bolza.SpectralTrace.NativeDeckLiftCycleAlgebra
