/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Bolza.DiagonalExample

@[expose] public section
noncomputable section
namespace Bolza.Gram

variable {U H : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (E : Submodule ℝ H) [E.HasOrthogonalProjection] (Q : U →ₗᵢ[ℝ] H)

def leakageOperator : U →L[ℝ] H :=
  (ContinuousLinearMap.id ℝ H - E.starProjection).comp Q.toContinuousLinearMap

def projectedMap : U →L[ℝ] H := E.starProjection.comp Q.toContinuousLinearMap

/-- The projected Gram pairing is the pullback of P, hence the Q* P Q form. -/
theorem projected_pairing (u v : U) :
    inner ℝ (E.starProjection (Q u)) (E.starProjection (Q v)) =
      inner ℝ (Q u) (E.starProjection (Q v)) := by
  rw [E.inner_starProjection_left_eq_right]
  rw [E.starProjection_eq_self_iff.mpr (E.starProjection_apply_mem (Q v))]

/-- Strict leakage control prevents loss of rank under the genuine projection. -/
theorem projected_injective (hleak : ‖leakageOperator E Q‖ < 1) :
    Function.Injective (projectedMap E Q) := by
  have hzero (u : U) (hu : E.starProjection (Q u) = 0) : u = 0 := by
    have h := (leakageOperator E Q).le_opNorm u
    change ‖Q u - E.starProjection (Q u)‖ ≤ ‖leakageOperator E Q‖ * ‖u‖ at h
    rw [hu, sub_zero, Q.norm_map] at h
    by_contra hne
    have hn : 0 < ‖u‖ := norm_pos_iff.mpr hne
    have hs := mul_lt_mul_of_pos_right hleak hn
    rw [one_mul] at hs
    exact (not_lt_of_ge h) hs
  intro u v huv
  change E.starProjection (Q u) = E.starProjection (Q v) at huv
  apply sub_eq_zero.mp
  apply hzero (u - v)
  simpa only [map_sub] using sub_eq_zero.mpr huv

/-- Reuse Mathlib's Gram positivity theorem once rank preservation is proved. -/
theorem projected_gram_posDef {n : Type*} [Finite n] (b : Module.Basis n ℝ U)
    (hleak : ‖leakageOperator E Q‖ < 1) :
    (Matrix.gram ℝ (fun i => E.starProjection (Q (b i)))).PosDef := by
  have hk : LinearMap.ker (projectedMap E Q).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr (projected_injective E Q hleak)
  exact Matrix.posDef_gram_of_linearIndependent
    (b.linearIndependent.map' (projectedMap E Q).toLinearMap hk)

open DiagonalExample

theorem subtype_leakage : leakageOperator triple triple.subtypeₗᵢ = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  change (v : H4) - triple.starProjection (v : H4) = 0
  rw [triple.starProjection_eq_self_iff.mpr v.property, sub_self]

/-- A concrete positive Gram matrix on the checked three-dimensional model eigenspace. -/
theorem diagonal_gram_posDef :
    (Matrix.gram ℝ (fun i : Fin (Module.finrank ℝ triple) =>
      triple.starProjection (((stdOrthonormalBasis ℝ triple) i) : H4))).PosDef := by
  apply projected_gram_posDef triple triple.subtypeₗᵢ (stdOrthonormalBasis ℝ triple).toBasis
  rw [subtype_leakage, ContinuousLinearMap.opNorm_zero]
  exact zero_lt_one

end Bolza.Gram
