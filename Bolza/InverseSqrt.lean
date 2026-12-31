/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace Bolza.InverseSqrt
open scoped MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The inverse of Mathlib's positive square root, not an assumed normalizing matrix. -/
def inverseSqrt (G : Matrix n n ℝ) : Matrix n n ℝ := Ring.inverse (CFC.sqrt G)

theorem sqrt_isUnit {G : Matrix n n ℝ} (hG : G.PosDef) : IsUnit (CFC.sqrt G) :=
  (CFC.isUnit_sqrt_iff G hG.posSemidef.nonneg).mpr hG.isUnit

theorem inverseSqrt_selfAdjoint (G : Matrix n n ℝ) : IsSelfAdjoint (inverseSqrt G) :=
  (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg G)).ringInverse

theorem inverseSqrt_nonneg {G : Matrix n n ℝ} (hG : G.PosDef) : 0 ≤ inverseSqrt G :=
  (CFC.ringInverse_nonneg_iff_nonneg_of_isUnit (sqrt_isUnit hG)).mpr (CFC.sqrt_nonneg G)

theorem inverseSqrt_mul_sqrt {G : Matrix n n ℝ} (hG : G.PosDef) :
    inverseSqrt G * CFC.sqrt G = 1 :=
  Ring.inverse_mul_cancel _ (sqrt_isUnit hG)

theorem sqrt_mul_inverseSqrt {G : Matrix n n ℝ} (hG : G.PosDef) :
    CFC.sqrt G * inverseSqrt G = 1 :=
  Ring.mul_inverse_cancel _ (sqrt_isUnit hG)

/-- The congruence identity needed for polar orthonormalization. -/
theorem inverseSqrt_congruence {G : Matrix n n ℝ} (hG : G.PosDef) :
    inverseSqrt G * G * inverseSqrt G = 1 := by
  calc
    _ = inverseSqrt G * (CFC.sqrt G * CFC.sqrt G) * inverseSqrt G := by
      rw [CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg]
    _ = 1 := by
      rw [← mul_assoc, inverseSqrt_mul_sqrt hG, one_mul, sqrt_mul_inverseSqrt hG]

theorem inverseSqrt_one : inverseSqrt (1 : Matrix n n ℝ) = 1 := by
  simp [inverseSqrt, CFC.sqrt_one]

/-- A nonidentity three-dimensional Gram matrix with an explicitly identified root. -/
theorem scalar_sqrt :
    CFC.sqrt ((9 / 25 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = (3 / 5 : ℝ) • 1 := by
  apply CFC.sqrt_unique
  · rw [smul_mul_smul_comm]
    norm_num
  · exact smul_nonneg (by norm_num) zero_le_one

theorem scalar_inverseSqrt :
    inverseSqrt ((9 / 25 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = (5 / 3 : ℝ) • 1 := by
  have hG : ((9 / 25 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  have hR : ((5 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
      CFC.sqrt ((9 / 25 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 1 := by
    rw [scalar_sqrt, smul_mul_smul_comm]
    norm_num
  calc
    _ = 1 * inverseSqrt ((9 / 25 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by rw [one_mul]
    _ = (((5 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
        CFC.sqrt ((9 / 25 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) *
        inverseSqrt ((9 / 25 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by rw [hR]
    _ = _ := by rw [mul_assoc, sqrt_mul_inverseSqrt hG, mul_one]

end Bolza.InverseSqrt
