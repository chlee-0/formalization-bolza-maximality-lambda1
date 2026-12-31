/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.QuantitativeNormalization
public import Bolza.EnergyGap

@[expose] public section
noncomputable section
namespace Bolza.FormTransfer
open scoped InnerProductSpace
open Orthonormalization
variable {U H n : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [Fintype n] [DecidableEq n]
  (b : OrthonormalBasis n ℝ U) (V E : Submodule ℝ H) [E.HasOrthogonalProjection]
  (Q : U →ₗᵢ[ℝ] H)
  (hQ : ∀ x, Q x ∈ V) (hpres : ∀ v : V, E.starProjection (v : H) ∈ V)

def trial (x : U) : V := ⟨Q x, hQ x⟩
def projectedTrial (x : U) : V := EnergyGap.projected V E hpres (trial V Q hQ x)
def normalizedTrial (x : U) : V := projectedTrial V E Q hQ hpres (correction b E Q x)
def error (x : U) : V := normalizedTrial b V E Q hQ hpres x - trial V Q hQ x

/-- The trial maps really take values in the specified form domain. -/
def trialLinearMap : U →ₗ[ℝ] V := Q.toLinearMap.codRestrict V hQ

def normalizedTrialLinearMap : U →ₗ[ℝ] V :=
  ((E.starProjection.toLinearMap.comp V.subtype).codRestrict V hpres).comp
    ((trialLinearMap V Q hQ).comp (correction b E Q).toLinearMap)

theorem trialLinearMap_apply (x : U) : trialLinearMap V Q hQ x = trial V Q hQ x := rfl

theorem normalizedTrialLinearMap_apply (x : U) :
    normalizedTrialLinearMap b V E Q hQ hpres x = normalizedTrial b V E Q hQ hpres x := rfl

theorem normalizedTrial_coe (x : U) :
    (normalizedTrial b V E Q hQ hpres x : H) = normalizedMap b E Q x := rfl

theorem projected_error (x : U) :
    EnergyGap.projected V E hpres (error b V E Q hQ hpres x) =
      projectedTrial V E Q hQ hpres ((correction b E Q - 1) x) := by
  apply Subtype.ext
  change E.starProjection (E.starProjection (Q (correction b E Q x)) - Q x) =
    E.starProjection (Q (correction b E Q x - x))
  rw [map_sub, Q.map_sub, map_sub,
    E.starProjection_eq_self_iff.mpr (E.starProjection_apply_mem _)]

theorem remainder_error (x : U) :
    EnergyGap.remainder V E hpres (error b V E Q hQ hpres x) =
      -EnergyGap.remainder V E hpres (trial V Q hQ x) := by
  apply Subtype.ext
  change (E.starProjection (Q (correction b E Q x)) - Q x) -
    E.starProjection (E.starProjection (Q (correction b E Q x)) - Q x) =
      -(Q x - E.starProjection (Q x))
  rw [map_sub, E.starProjection_eq_self_iff.mpr (E.starProjection_apply_mem _)]
  abel

variable (q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Λ : ℝ)
  (hsym : ∀ u v, q u v = q v u)
  (heigen : ∀ (e v : V), (e : H) ∈ E → q e v = Λ * ⟪e, v⟫_ℝ)

include hsym heigen

/-- Exact form-domain splitting, including the normalization error inside E. -/
theorem error_energy_identity (x : U) :
    q (error b V E Q hQ hpres x) (error b V E Q hQ hpres x) =
      Λ * ‖projectedTrial V E Q hQ hpres ((correction b E Q - 1) x)‖ ^ 2 +
      q (EnergyGap.remainder V E hpres (trial V Q hQ x))
        (EnergyGap.remainder V E hpres (trial V Q hQ x)) := by
  rw [EnergyGap.form_split V E hpres q Λ hsym heigen,
    projected_error, remainder_error]
  simp only [map_neg, LinearMap.neg_apply, neg_neg]

/-- Energy control uses the complementary form gap, not just L2 angle control. -/
theorem error_energy_le (γ : ℝ) (hγ : 0 < γ) (hΛ : 0 ≤ Λ)
    (hgap : ∀ w : V, (w : H) ∈ Eᗮ → (Λ + γ) * ‖w‖ ^ 2 ≤ q w w)
    (τ : ℝ) (_hτ : 0 ≤ τ) (hc : ‖correction b E Q - 1‖ ≤ τ) (x : U) :
    q (error b V E Q hQ hpres x) (error b V E Q hQ hpres x) ≤
      Λ * (τ * ‖x‖) ^ 2 +
        (1 + Λ / γ) * EnergyGap.deficit V q Λ (trial V Q hQ x) := by
  have hp : ‖projectedTrial V E Q hQ hpres ((correction b E Q - 1) x)‖ ≤ τ * ‖x‖ := by
    change ‖E.starProjection (Q ((correction b E Q - 1) x))‖ ≤ _
    calc
      _ ≤ ‖Q ((correction b E Q - 1) x)‖ := E.norm_starProjection_apply_le _
      _ = ‖(correction b E Q - 1) x‖ := Q.norm_map _
      _ ≤ _ := ((correction b E Q - 1).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right hc (norm_nonneg x))
  have hp2 := pow_le_pow_left₀ (norm_nonneg _) hp 2
  have hr := (EnergyGap.projection_bounds V E hpres q Λ hsym heigen γ hγ hΛ hgap
    (trial V Q hQ x)).2.2
  rw [error_energy_identity b V E Q hQ hpres q Λ hsym heigen]
  exact add_le_add (mul_le_mul_of_nonneg_left hp2 hΛ) hr

/-- Fully connected quantitative estimate for the constructed polar normalization. -/
theorem polar_error_energy_le (γ : ℝ) (hγ : 0 < γ) (hΛ : 0 ≤ Λ)
    (hgap : ∀ w : V, (w : H) ∈ Eᗮ → (Λ + γ) * ‖w‖ ^ 2 ≤ q w w)
    (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hleak : ‖Gram.leakageOperator E Q‖ ≤ ε) (x : U) :
    q (error b V E Q hQ hpres x) (error b V E Q hQ hpres x) ≤
      Λ * (((1 / Real.sqrt (1 - ε ^ 2)) ^ 2 * ε ^ 2) * ‖x‖) ^ 2 +
        (1 + Λ / γ) * EnergyGap.deficit V q Λ (trial V Q hQ x) :=
  error_energy_le b V E Q hQ hpres q Λ hsym heigen γ hγ hΛ hgap _
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (correction_sub_one_le b E Q ε hε hε1 hleak) x

end Bolza.FormTransfer
