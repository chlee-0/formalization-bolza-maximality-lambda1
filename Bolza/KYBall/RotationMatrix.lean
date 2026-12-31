/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.KYBall.SignedRotation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Matrix realization of the KY signed rotations and their twists. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.RotationMatrix

open SignedRotation

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def columnMatrix (p : Equiv.Perm (Fin 3)) (s : Vec) : Mat :=
  fun i j => if p j = i then s j else 0

def twistMatrix (g : Rotation) : Mat := columnMatrix g.perm g.twistSign

def rotationMatrix (g : Rotation) : Mat := parity g.perm • twistMatrix g

theorem twistMatrix_mulVec (g : Rotation) (x : Vec) :
    (twistMatrix g).mulVec x = D g x := by
  funext j
  obtain ⟨i, rfl⟩ := g.perm.surjective j
  simp [Matrix.mulVec, dotProduct, twistMatrix, columnMatrix, D, g.perm.injective.eq_iff, ite_mul]

theorem rotationMatrix_mulVec (g : Rotation) (x : Vec) :
    (rotationMatrix g).mulVec x = P g x := by
  rw [rotationMatrix, Matrix.smul_mulVec, twistMatrix_mulVec, P]

theorem det_columnMatrix (p : Equiv.Perm (Fin 3)) (s : Vec) :
    (columnMatrix p s).det = parity p * (s 0 * s 1 * s 2) := by
  have hdiag : (columnMatrix p s).submatrix p id = Matrix.diagonal s := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [columnMatrix]
    · simp [Matrix.submatrix_apply, columnMatrix, p.injective.eq_iff, Matrix.diagonal_apply,
        hij, Ne.symm hij]
  have h : parity p * (columnMatrix p s).det = s 0 * s 1 * s 2 := by
    have he := Matrix.det_permute p (columnMatrix p s)
    rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_three] at he
    exact he.symm
  calc
    _ = parity p * (parity p * (columnMatrix p s).det) := by
      rw [← mul_assoc, ← pow_two, parity_sq, one_mul]
    _ = _ := by rw [h]

theorem det_twistMatrix (g : Rotation) : (twistMatrix g).det = parity g.perm := by
  rw [twistMatrix, det_columnMatrix, g.twistSign_prod, mul_one]

theorem det_rotationMatrix (g : Rotation) : (rotationMatrix g).det = 1 := by
  rw [rotationMatrix, Matrix.det_smul, det_twistMatrix, Fintype.card_fin]
  calc
    _ = (parity g.perm ^ 2) ^ 2 := by ring
    _ = 1 := by rw [parity_sq, one_pow]

/-- Every determinant-one signed column permutation is represented by a
`Rotation`. The stored signs are the signs of its permutation twist. -/
theorem exists_rotation (p : Equiv.Perm (Fin 3)) (s : Vec) (hs : ∀ i, s i ^ 2 = 1)
    (hdet : (columnMatrix p s).det = 1) :
    ∃ g : Rotation, g.perm = p ∧ rotationMatrix g = columnMatrix p s := by
  rw [det_columnMatrix] at hdet
  have hprod : s 0 * s 1 * s 2 = parity p := by
    calc
      _ = parity p * (parity p * (s 0 * s 1 * s 2)) := by
        rw [← mul_assoc, ← pow_two, parity_sq, one_mul]
      _ = _ := by rw [hdet, mul_one]
  let g : Rotation :=
    ⟨p, fun i => parity p * s i, fun i => by rw [mul_pow, parity_sq, hs, one_mul], by
      calc
        _ = (parity p) ^ 3 * (s 0 * s 1 * s 2) := by ring
        _ = (parity p ^ 2) ^ 2 := by rw [hprod]; ring
        _ = 1 := by rw [parity_sq, one_pow]⟩
  refine ⟨g, rfl, ?_⟩
  ext i j
  change parity p * (if p j = i then parity p * s j else 0) = _
  by_cases h : p j = i
  · simp only [columnMatrix, h, if_true]
    rw [← mul_assoc, ← pow_two, parity_sq, one_mul]
  · simp [columnMatrix, h]

theorem conjugate_entry (g : Rotation) (A : Mat) (j k : Fin 3) :
    (rotationMatrix g * A * (rotationMatrix g).transpose) (g.perm j) (g.perm k) =
      g.twistSign j * g.twistSign k * A j k := by
  have h (i l : Fin 3) :
      rotationMatrix g (g.perm i) l = if l = i then parity g.perm * g.twistSign l else 0 := by
    simp [rotationMatrix, twistMatrix, columnMatrix, Matrix.smul_apply, smul_eq_mul,
      g.perm.injective.eq_iff, mul_ite]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, h, ite_mul, zero_mul, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  calc
    _ = parity g.perm ^ 2 * (g.twistSign j * g.twistSign k * A j k) := by ring
    _ = _ := by rw [parity_sq, one_mul]

end Bolza.KYBall.RotationMatrix
