/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.Orthonormalization
public import Bolza.PositiveNormalization

@[expose] public section
noncomputable section
namespace Bolza.Orthonormalization
open scoped InnerProductSpace MatrixOrder
variable {U H n : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [Fintype n] [DecidableEq n]
  (b : OrthonormalBasis n ℝ U) (E : Submodule ℝ H) [E.HasOrthogonalProjection]
  (Q : U →ₗᵢ[ℝ] H)

theorem correction_positive (hleak : ‖Gram.leakageOperator E Q‖ < 1) :
    (correction b E Q).IsPositive := by
  have hM : (LinearMap.toMatrixOrthonormal b (correctionLinear b E Q)).PosSemidef := by
    change ((LinearMap.toMatrixOrthonormal b)
      ((LinearMap.toMatrixOrthonormal b).symm _)).PosSemidef
    rw [StarAlgEquiv.apply_symm_apply]
    exact Matrix.nonneg_iff_posSemidef.mp
      (InverseSqrt.inverseSqrt_nonneg (gramMatrix_posDef b E Q hleak))
  exact (LinearMap.posSemidef_toMatrix_iff b).mp hM

theorem gram_complement : 1 - gramOperator E Q =
    (Gram.leakageOperator E Q).adjoint.comp (Gram.leakageOperator E Q) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [sub_apply, one_apply_eq_self, inner_sub_left,
    gramOperator_inner, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left]
  change ⟪x, y⟫_ℝ - ⟪E.starProjection (Q x), E.starProjection (Q y)⟫_ℝ =
    ⟪Q x - E.starProjection (Q x), Q y - E.starProjection (Q y)⟫_ℝ
  have h1 := Gram.projected_pairing E Q x y
  have h2 := E.inner_starProjection_left_eq_right (Q x) (Q y)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, Q.inner_map_map]
  linarith

theorem gram_error_norm : ‖1 - gramOperator E Q‖ = ‖Gram.leakageOperator E Q‖ ^ 2 := by
  rw [gram_complement, ContinuousLinearMap.norm_adjoint_comp_self, pow_two]

theorem correction_congruence_continuous (hleak : ‖Gram.leakageOperator E Q‖ < 1) :
    correction b E Q * gramOperator E Q * correction b E Q = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg (fun A : U →ₗ[ℝ] U => A x) (correction_congruence b E Q hleak)

/-- A quadratic bound; its explicit scalar factor is ε²/(1-ε²). -/
theorem correction_sub_one_le (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hleak : ‖Gram.leakageOperator E Q‖ ≤ ε) :
    ‖correction b E Q - 1‖ ≤ (1 / Real.sqrt (1 - ε ^ 2)) ^ 2 * ε ^ 2 := by
  have h := PositiveNormalization.sub_one_norm_le (correction b E Q) (gramOperator E Q)
    (correction_positive b E Q (hleak.trans_lt hε1))
    (correction_congruence_continuous b E Q (hleak.trans_lt hε1))
  rw [gram_error_norm] at h
  have hS := correction_norm_le b E Q ε hε hε1 hleak
  have hS2 := pow_le_pow_left₀ (norm_nonneg (correction b E Q)) hS 2
  have hL2 := pow_le_pow_left₀ (norm_nonneg (Gram.leakageOperator E Q)) hleak 2
  calc
    _ ≤ ‖correction b E Q‖ ^ 2 * ‖Gram.leakageOperator E Q‖ ^ 2 := by nlinarith [h]
    _ ≤ (1 / Real.sqrt (1 - ε ^ 2)) ^ 2 * ε ^ 2 :=
      mul_le_mul hS2 hL2 (sq_nonneg _) (sq_nonneg _)

/-- Orthogonal splitting controls the actual normalized-to-trial L2 error. -/
theorem normalized_error_norm_sq_le (ε τ : ℝ)
    (hleak : ‖Gram.leakageOperator E Q‖ ≤ ε) (hc : ‖correction b E Q - 1‖ ≤ τ) (x : U) :
    ‖normalizedMap b E Q x - Q x‖ ^ 2 ≤ (τ ^ 2 + ε ^ 2) * ‖x‖ ^ 2 := by
  have hv : normalizedMap b E Q x - Q x =
      Gram.projectedMap E Q ((correction b E Q - 1) x) - Gram.leakageOperator E Q x := by
    change E.starProjection (Q (correction b E Q x)) - Q x =
      E.starProjection (Q (correction b E Q x - x)) - (Q x - E.starProjection (Q x))
    rw [Q.map_sub, map_sub]
    abel
  have ho0 : ⟪Gram.leakageOperator E Q x,
      Gram.projectedMap E Q ((correction b E Q - 1) x)⟫_ℝ = 0 :=
    E.starProjection_inner_eq_zero (Q x) _ (E.starProjection_apply_mem _)
  have ho : ⟪Gram.projectedMap E Q ((correction b E Q - 1) x),
      -Gram.leakageOperator E Q x⟫_ℝ = 0 := by
    rw [inner_neg_right, real_inner_comm, ho0, neg_zero]
  have hpyt := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  simp only [← sub_eq_add_neg, norm_neg, ← pow_two] at hpyt
  have hp : ‖Gram.projectedMap E Q ((correction b E Q - 1) x)‖ ≤ τ * ‖x‖ := by
    calc
      _ ≤ ‖Q ((correction b E Q - 1) x)‖ := E.norm_starProjection_apply_le _
      _ = ‖(correction b E Q - 1) x‖ := Q.norm_map _
      _ ≤ _ := ((correction b E Q - 1).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right hc (norm_nonneg x))
  have hl : ‖Gram.leakageOperator E Q x‖ ≤ ε * ‖x‖ :=
    ((Gram.leakageOperator E Q).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hleak (norm_nonneg x))
  have hp2 := pow_le_pow_left₀ (norm_nonneg _) hp 2
  have hl2 := pow_le_pow_left₀ (norm_nonneg _) hl 2
  rw [hv, hpyt]
  nlinarith

theorem polar_error_norm_sq_le (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hleak : ‖Gram.leakageOperator E Q‖ ≤ ε) (x : U) :
    ‖normalizedMap b E Q x - Q x‖ ^ 2 ≤
      (((1 / Real.sqrt (1 - ε ^ 2)) ^ 2 * ε ^ 2) ^ 2 + ε ^ 2) * ‖x‖ ^ 2 :=
  normalized_error_norm_sq_le b E Q ε _ hleak
    (correction_sub_one_le b E Q ε hε hε1 hleak) x

end Bolza.Orthonormalization
