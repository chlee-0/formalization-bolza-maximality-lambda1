/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.KYBall.RotationMatrix
import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The antipodal action and the signed rotations determine KY's linear splitting. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.Splitting

open SignedRotation RotationMatrix
open scoped BigOperators

/-- The KY splitting, in the order `(X,Y,Z)`. -/
def O (y : Vec) : Mat :=
  !![0, y 2, y 1; y 2, 0, y 0; y 1, y 0, 0]

private theorem eliminate_x (B : (Vec × Vec) →ₗ[ℝ] Mat)
    (hanti : ∀ x y, B (-x, y) = B (x, y)) (x y : Vec) : B (x, y) = B (0, y) := by
  have hn : B (x, 0) = 0 := by
    have he := hanti x 0
    have hv : -(x, (0 : Vec)) = (-x, 0) := by simp
    rw [← hv, map_neg] at he
    ext i j
    have hi := congrArg (fun M : Mat => M i j) he
    change -(B (x, 0) i j) = B (x, 0) i j at hi
    change B (x, 0) i j = 0
    linarith only [hi]
  calc
    B (x, y) = B ((x, 0) + (0, y)) := by simp
    _ = B (0, y) := by rw [map_add, hn, zero_add]

private theorem coefficient_action (C : Vec →ₗ[ℝ] Mat)
    (hC : ∀ g y, C (D g y) = rotationMatrix g * C y * (rotationMatrix g).transpose)
    (g : Rotation) (i j k : Fin 3) :
    g.twistSign i * C (axis (g.perm i)) (g.perm j) (g.perm k) =
      g.twistSign j * g.twistSign k * C (axis i) j k := by
  have h := congrArg (fun M : Mat => M (g.perm j) (g.perm k)) (hC g (axis i))
  change C (D g (axis i)) (g.perm j) (g.perm k) =
    (rotationMatrix g * C (axis i) * (rotationMatrix g).transpose) (g.perm j) (g.perm k) at h
  rw [D_axis, map_smul, conjugate_entry] at h
  exact h

private theorem coefficient_shape (C : Vec →ₗ[ℝ] Mat)
    (hC : ∀ g y, C (D g y) = rotationMatrix g * C y * (rotationMatrix g).transpose)
    (i j k : Fin 3) :
    C (axis i) j k =
      if i ≠ j ∧ i ≠ k ∧ j ≠ k then C (axis 2) 0 1 else 0 := by
  let A : Fin 3 → Fin 3 → Fin 3 → ℝ := fun a b c => C (axis a) b c
  have hf (a i j k : Fin 3) :
      A i j k = (evenFlip a).twistSign i * (evenFlip a).twistSign j *
        (evenFlip a).twistSign k * A i j k := by
    let g := evenFlip a
    have h : g.twistSign i * A i j k = g.twistSign j * g.twistSign k * A i j k :=
      coefficient_action C hC g i j k
    calc
      A i j k = g.twistSign i * (g.twistSign i * A i j k) := by
        rw [← mul_assoc, ← pow_two, g.twistSign_sq, one_mul]
      _ = g.twistSign i * (g.twistSign j * g.twistSign k * A i j k) :=
        congrArg (fun v : ℝ => g.twistSign i * v) h
      _ = g.twistSign i * g.twistSign j * g.twistSign k * A i j k := by ring
  have hp (p : Equiv.Perm (Fin 3)) (i j k : Fin 3) : A (p i) (p j) (p k) = A i j k := by
    simpa [A, permRotation] using coefficient_action C hC (permRotation p) i j k
  have hbase : A 2 0 1 = A 0 1 2 := by
    simpa using distinct_coefficients A hf hp 2 0 1
  simpa only [← hbase] using distinct_coefficients A hf hp i j k

/-- Replacing `e` by `-e` in both slots of the quadratic form cancels
the two signs. The matrix condition is `B (-x, y) = B (x, y)`. The
coefficient is the `(0,1)` entry at `(0, axis 2)`, as in KY. -/
theorem ky_split (B : (Vec × Vec) →ₗ[ℝ] Mat) (_hsym : ∀ x y, (B (x, y)).IsSymm)
    (hrotation : ∀ g x y,
      B (D g x, D g y) = rotationMatrix g * B (x, y) * (rotationMatrix g).transpose)
    (hanti : ∀ x y, B (-x, y) = B (x, y)) (x y : Vec) :
    B (x, y) = B (0, axis 2) 0 1 • O y := by
  let C : Vec →ₗ[ℝ] Mat := B.comp (LinearMap.inr ℝ Vec Vec)
  have hzero (g : Rotation) : D g 0 = 0 := by
    funext i
    simp [D]
  have hC (g : Rotation) (y : Vec) :
      C (D g y) = rotationMatrix g * C y * (rotationMatrix g).transpose := by
    simpa only [C, LinearMap.comp_apply, LinearMap.inr_apply, hzero] using hrotation g 0 y
  have hlin : C y = ∑ i, y i • C (axis i) := by
    calc
      C y = C (∑ i, y i • axis i) := by rw [sum_smul_axis]
      _ = _ := by rw [map_sum]; simp_rw [map_smul]
  rw [eliminate_x B hanti]
  change C y = C (axis 2) 0 1 • O y
  conv_lhs => rw [hlin, Fin.sum_univ_three]
  ext j k
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [coefficient_shape C hC 0 j k, coefficient_shape C hC 1 j k, coefficient_shape C hC 2 j k]
  fin_cases j <;> fin_cases k <;> norm_num [O] <;> ring

end Bolza.KYBall.Splitting
