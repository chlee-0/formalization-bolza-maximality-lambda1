/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.Gram
public import Bolza.InverseSqrt
public import Mathlib.Analysis.InnerProductSpace.Positive

@[expose] public section
noncomputable section
namespace Bolza.Orthonormalization
open scoped InnerProductSpace

variable {U H n : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [Fintype n] [DecidableEq n]
  (b : OrthonormalBasis n ℝ U) (E : Submodule ℝ H) [E.HasOrthogonalProjection]
  (Q : U →ₗᵢ[ℝ] H)

def gramOperator : U →L[ℝ] U :=
  (Gram.projectedMap E Q).adjoint.comp (Gram.projectedMap E Q)

omit [FiniteDimensional ℝ U] in
theorem gramOperator_inner (u v : U) :
    ⟪gramOperator E Q u, v⟫_ℝ =
      ⟪Gram.projectedMap E Q u, Gram.projectedMap E Q v⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_left _ v _

def gramMatrix : Matrix n n ℝ :=
  LinearMap.toMatrixOrthonormal b (gramOperator E Q).toLinearMap

theorem gramMatrix_eq : gramMatrix b E Q =
    Matrix.gram ℝ (fun i => E.starProjection (Q (b i))) := by
  ext i j
  rw [gramMatrix, LinearMap.toMatrixOrthonormal_apply_apply, Matrix.gram_apply]
  exact ContinuousLinearMap.adjoint_inner_right _ _ _

theorem gramMatrix_posDef (hleak : ‖Gram.leakageOperator E Q‖ < 1) :
    (gramMatrix b E Q).PosDef := by
  rw [gramMatrix_eq]
  exact Gram.projected_gram_posDef E Q b.toBasis hleak

/-- Transport the constructed matrix inverse square root through an orthonormal basis. -/
def correctionLinear : U →ₗ[ℝ] U :=
  (LinearMap.toMatrixOrthonormal b).symm (InverseSqrt.inverseSqrt (gramMatrix b E Q))

def correction : U →L[ℝ] U := (correctionLinear b E Q).toContinuousLinearMap

theorem correction_selfAdjoint : IsSelfAdjoint (correctionLinear b E Q) :=
  (InverseSqrt.inverseSqrt_selfAdjoint (gramMatrix b E Q)).map
    (LinearMap.toMatrixOrthonormal b).symm

theorem correction_congruence (hleak : ‖Gram.leakageOperator E Q‖ < 1) :
    correctionLinear b E Q * (gramOperator E Q).toLinearMap * correctionLinear b E Q = 1 := by
  have hc := congrArg (LinearMap.toMatrixOrthonormal b).symm
    (InverseSqrt.inverseSqrt_congruence (gramMatrix_posDef b E Q hleak))
  rw [map_mul, map_mul, map_one] at hc
  have hg : (LinearMap.toMatrixOrthonormal b).symm (gramMatrix b E Q) =
      (gramOperator E Q).toLinearMap := (LinearMap.toMatrixOrthonormal b).symm_apply_apply _
  rw [hg] at hc
  exact hc

def normalizedMap : U →L[ℝ] H :=
  (Gram.projectedMap E Q).comp (correction b E Q)

theorem normalizedMap_apply (x : U) :
    normalizedMap b E Q x = E.starProjection (Q (correction b E Q x)) := rfl

theorem normalized_norm (hleak : ‖Gram.leakageOperator E Q‖ < 1) (x : U) :
    ‖normalizedMap b E Q x‖ = ‖x‖ := by
  have hc := congrArg (fun A : U →ₗ[ℝ] U => ⟪A x, x⟫_ℝ)
    (correction_congruence b E Q hleak)
  change ⟪correctionLinear b E Q (gramOperator E Q (correctionLinear b E Q x)), x⟫_ℝ =
    ⟪x, x⟫_ℝ at hc
  have hs : (correctionLinear b E Q).IsSymmetric :=
    (LinearMap.isSymmetric_iff_isSelfAdjoint _).mpr (correction_selfAdjoint b E Q)
  rw [hs, gramOperator_inner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hc
  change ‖normalizedMap b E Q x‖ ^ 2 = ‖x‖ ^ 2 at hc
  nlinarith [norm_nonneg (normalizedMap b E Q x), norm_nonneg x]

/-- The polar normalization is an isometry; its proof comes from the actual Gram square root. -/
def normalizedIsometry (hleak : ‖Gram.leakageOperator E Q‖ < 1) : U →ₗᵢ[ℝ] H where
  toLinearMap := (normalizedMap b E Q).toLinearMap
  norm_map' := normalized_norm b E Q hleak

theorem normalized_adjoint_comp_self (hleak : ‖Gram.leakageOperator E Q‖ < 1) :
    (normalizedMap b E Q).adjoint.comp (normalizedMap b E Q) = 1 :=
  (normalizedIsometry b E Q hleak).adjoint_comp_self

theorem normalized_mem (x : U) : normalizedMap b E Q x ∈ E :=
  E.starProjection_apply_mem _

/-- Dimension equality promotes the constructed injection into a basis of E. -/
theorem normalized_range [FiniteDimensional ℝ E]
    (hleak : ‖Gram.leakageOperator E Q‖ < 1)
    (hdim : Module.finrank ℝ U = Module.finrank ℝ E) :
    LinearMap.range (normalizedMap b E Q).toLinearMap = E := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro y ⟨x, rfl⟩
    exact normalized_mem b E Q x
  · exact (LinearMap.finrank_range_of_inj
      (normalizedIsometry b E Q hleak).injective).trans hdim

omit [FiniteDimensional ℝ U] [CompleteSpace U] [CompleteSpace H] in
/-- All norms here are Hilbert-space operator norms; no entrywise matrix norm is used. -/
theorem projected_lower (ε : ℝ) (_hε : 0 ≤ ε)
    (hleak : ‖Gram.leakageOperator E Q‖ ≤ ε) (x : U) :
    (1 - ε ^ 2) * ‖x‖ ^ 2 ≤ ‖Gram.projectedMap E Q x‖ ^ 2 := by
  have horth : ⟪E.starProjection (Q x), Q x - E.starProjection (Q x)⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact E.starProjection_inner_eq_zero (Q x) _ (E.starProjection_apply_mem (Q x))
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hsum : E.starProjection (Q x) + (Q x - E.starProjection (Q x)) = Q x := by abel
  rw [hsum, Q.norm_map] at hp
  simp only [← pow_two] at hp
  change ‖x‖ ^ 2 = ‖Gram.projectedMap E Q x‖ ^ 2 +
    ‖Gram.leakageOperator E Q x‖ ^ 2 at hp
  have hl : ‖Gram.leakageOperator E Q x‖ ≤ ε * ‖x‖ :=
    ((Gram.leakageOperator E Q).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hleak (norm_nonneg x))
  have hs := pow_le_pow_left₀ (norm_nonneg (Gram.leakageOperator E Q x)) hl 2
  nlinarith

/-- Quantitative size of the actual inverse Gram square root in the Hilbert norm. -/
theorem correction_norm_le (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hleak : ‖Gram.leakageOperator E Q‖ ≤ ε) :
    ‖correction b E Q‖ ≤ 1 / Real.sqrt (1 - ε ^ 2) := by
  have ha : 0 < 1 - ε ^ 2 := by nlinarith
  have hs : 0 < Real.sqrt (1 - ε ^ 2) := Real.sqrt_pos.mpr ha
  apply (correction b E Q).opNorm_le_bound (div_nonneg zero_le_one hs.le)
  intro x
  have hl := projected_lower E Q ε hε hleak (correction b E Q x)
  have hn := normalized_norm b E Q (hleak.trans_lt hε1) x
  change ‖Gram.projectedMap E Q (correction b E Q x)‖ = ‖x‖ at hn
  rw [hn] at hl
  have hsq : (Real.sqrt (1 - ε ^ 2) * ‖correction b E Q x‖) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ha.le]
    exact hl
  have h := (sq_le_sq₀ (mul_nonneg hs.le (norm_nonneg _)) (norm_nonneg x)).mp hsq
  have hd : ‖correction b E Q x‖ ≤ ‖x‖ / Real.sqrt (1 - ε ^ 2) :=
    (le_div_iff₀ hs).mpr (by nlinarith [h])
  simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hd

/-- Nonzero three-dimensional instance on the checked diagonal eigenspace. -/
theorem diagonal_normalized_range :
    LinearMap.range (normalizedMap (stdOrthonormalBasis ℝ DiagonalExample.triple)
      DiagonalExample.triple DiagonalExample.triple.subtypeₗᵢ).toLinearMap =
        DiagonalExample.triple := by
  apply normalized_range
  · rw [Gram.subtype_leakage, ContinuousLinearMap.opNorm_zero]
    exact zero_lt_one
  · rfl

end Bolza.Orthonormalization
