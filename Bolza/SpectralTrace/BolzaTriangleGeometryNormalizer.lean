/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.BolzaTriangleGeometrySideWords
public import Bolza.R2EOctagonBelyiSide.Character
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The new half-turn and the old centre rotation generate an overgroup of the
literal octagon group. Normality follows from the exact side words.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.BolzaTriangleGeometryNormalizer

open scoped UpperHalfPlane MatrixGroups
open Matrix.SpecialLinearGroup
open Bolza.BolzaQuaternionOrder (lambdaB sides toSL g0 g1 g2 g3 g0_norm g1_norm g2_norm g3_norm)
open Bolza.R2AOctagonGenerators (lambdaB_eq_closure)
open Bolza.R2AOctagonGenerators.MatrixBase (D R coe_D matrix_eq_of_entries)
open Bolza.R2AOctagonGenerators.MatrixRelations (coe_R_pow_four)
open Bolza.R2EOctagonBelyiSide.Action (octagonGroup rotation r)
open Bolza.R2EOctagonBelyiSide.Character (mem_sides_iff sidesNormal)
open Bolza.SpectralTrace.BolzaTriangleGeometryBase
open Bolza.SpectralTrace.BolzaTriangleGeometrySideWords
open ThinPartUniformizingAction (nativeSL2 nativeSL2_neg)

local notation "S₀" => toSL g0 g0_norm
local notation "S₁" => toSL g1 g1_norm
local notation "S₂" => toSL g2 g2_norm
local notation "S₃" => toSL g3 g3_norm

private theorem side_motion_mem {g : SL(2, ℝ)} (hg : g ∈ sides) :
    nativeSL2 g ∈ octagonGroup :=
  ⟨g, Subgroup.subset_closure hg, rfl⟩

private theorem conjugate_side_mem {g : SL(2, ℝ)} (hg : g ∈ sides) :
    edgeMotion * nativeSL2 g * edgeMotion⁻¹ ∈ octagonGroup := by
  have h₀ : nativeSL2 S₀ ∈ octagonGroup := side_motion_mem (by simp [sides])
  have h₁ : nativeSL2 S₁ ∈ octagonGroup := side_motion_mem (by simp [sides])
  have h₂ : nativeSL2 S₂ ∈ octagonGroup := side_motion_mem (by simp [sides])
  have h₃ : nativeSL2 S₃ ∈ octagonGroup := side_motion_mem (by simp [sides])
  change nativeSL2 edgeHalfTurn * nativeSL2 g * (nativeSL2 edgeHalfTurn)⁻¹ ∈ octagonGroup
  rw [← map_inv, ← map_mul, ← map_mul]
  simp only [sides, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · rw [conjugate_side_zero, map_inv]
    exact octagonGroup.inv_mem h₀
  · rw [conjugate_side_one, map_mul, map_inv, map_inv]
    exact octagonGroup.mul_mem (octagonGroup.inv_mem h₃) (octagonGroup.inv_mem h₀)
  · rw [conjugate_side_two, nativeSL2_neg, map_mul, map_mul, map_inv, map_inv]
    exact octagonGroup.mul_mem (octagonGroup.mul_mem (octagonGroup.inv_mem h₃) h₂)
      (octagonGroup.inv_mem h₁)
  · rw [conjugate_side_three, map_mul, map_inv]
    exact octagonGroup.mul_mem h₀ (octagonGroup.inv_mem h₁)

private theorem edge_conjugation_closed (g : ℍ ≃ᵢ ℍ) (hg : g ∈ octagonGroup) :
    edgeMotion * g * edgeMotion⁻¹ ∈ octagonGroup := by
  have hle : octagonGroup ≤ octagonGroup.comap (MulAut.conj edgeMotion).toMonoidHom := by
    change lambdaB.map nativeSL2 ≤ _
    rw [lambdaB, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨A, hA, rfl⟩
    exact conjugate_side_mem hA
  exact hle hg

theorem edgeMotion_normalizes : edgeMotion ∈ Subgroup.normalizer octagonGroup := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro g
  refine ⟨edge_conjugation_closed g, fun hg => ?_⟩
  have he : edgeMotion⁻¹ = edgeMotion :=
    (eq_inv_of_mul_eq_one_right (by simpa only [pow_two] using edgeMotion_sq)).symm
  have hback := edge_conjugation_closed (edgeMotion * g * edgeMotion⁻¹) hg
  rw [he, show edgeMotion * (edgeMotion * g * edgeMotion) * edgeMotion =
    edgeMotion ^ 2 * g * edgeMotion ^ 2 by simp only [pow_two, mul_assoc],
    edgeMotion_sq, one_mul, mul_one] at hback
  exact hback

theorem rotation_normalizes : R2EOctagonBelyiSide.Action.rotation ∈ Subgroup.normalizer octagonGroup := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro g
  constructor
  · intro h
    let k := (⟨g, Bolza.R2EOctagonBelyiSide.Action.octagon_le_triangle h⟩ :
      Bolza.R2EOctagonBelyiSide.Action.triangleGroup)
    exact (mem_sides_iff (r * k * r⁻¹)).mp
      (sidesNormal.conj_mem k ((mem_sides_iff k).mpr h) r)
  · intro h
    let k := (⟨R2EOctagonBelyiSide.Action.rotation * g * R2EOctagonBelyiSide.Action.rotation⁻¹,
      Bolza.R2EOctagonBelyiSide.Action.octagon_le_triangle h⟩ :
        Bolza.R2EOctagonBelyiSide.Action.triangleGroup)
    have hk := (mem_sides_iff (r⁻¹ * k * (r⁻¹)⁻¹)).mp
      (sidesNormal.conj_mem k ((mem_sides_iff k).mpr h) r⁻¹)
    change R2EOctagonBelyiSide.Action.rotation⁻¹ * (R2EOctagonBelyiSide.Action.rotation * g * R2EOctagonBelyiSide.Action.rotation⁻¹) * (R2EOctagonBelyiSide.Action.rotation⁻¹)⁻¹ ∈ octagonGroup at hk
    simpa [mul_assoc] using hk

theorem faceMotion_normalizes : faceMotion ∈ Subgroup.normalizer octagonGroup := by
  rw [faceMotion_eq]
  exact (Subgroup.normalizer (octagonGroup : Set (ℍ ≃ᵢ ℍ))).mul_mem edgeMotion_normalizes rotation_normalizes

/-- The overgroup generated by the motions at the octahedral edge midpoint and vertex. -/
def orientedGroup : Subgroup (ℍ ≃ᵢ ℍ) :=
  Subgroup.closure ({edgeMotion, R2EOctagonBelyiSide.Action.rotation} : Set (ℍ ≃ᵢ ℍ))

theorem twice_edge_diameter : (edgeHalfTurn * R ^ 4) ^ 2 = D := by
  have hM : (↑(edgeHalfTurn * R ^ 4) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![edgeHeight, 0; 0, inverseEdgeHeight] := by
    simp only [coe_mul, coe_edgeHalfTurn, coe_R_pow_four, Matrix.mul_fin_two]
    apply matrix_eq_of_entries <;> ring
  apply Subtype.ext
  rw [pow_two, coe_mul, hM, coe_D, Matrix.mul_fin_two]
  apply matrix_eq_of_entries
  · linear_combination edgeHeight_sq
  · ring
  · ring
  · linear_combination inverseEdgeHeight_sq

theorem octagon_le_orientedGroup : octagonGroup ≤ orientedGroup := by
  have he : edgeMotion ∈ orientedGroup := Subgroup.subset_closure (by simp)
  have hr : R2EOctagonBelyiSide.Action.rotation ∈ orientedGroup := Subgroup.subset_closure (by simp)
  have hd : nativeSL2 D ∈ orientedGroup := by
    rw [← twice_edge_diameter]
    simp only [map_pow, map_mul]
    exact orientedGroup.pow_mem (orientedGroup.mul_mem he (orientedGroup.pow_mem hr 4)) 2
  change lambdaB.map nativeSL2 ≤ orientedGroup
  rw [lambdaB_eq_closure, MonoidHom.map_closure, Subgroup.closure_le]
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  simp only [map_mul, map_inv, map_pow]
  exact orientedGroup.mul_mem
    (orientedGroup.mul_mem (orientedGroup.inv_mem (orientedGroup.pow_mem hr j.val)) hd)
    (orientedGroup.pow_mem hr j.val)

theorem orientedGroup_le_normalizer : orientedGroup ≤ Subgroup.normalizer octagonGroup := by
  unfold orientedGroup
  rw [Subgroup.closure_le]
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl
  · exact edgeMotion_normalizes
  · exact rotation_normalizes

theorem octagon_normal_in_orientedGroup : (octagonGroup.subgroupOf orientedGroup).Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer octagon_le_orientedGroup).mpr
    orientedGroup_le_normalizer

end Bolza.SpectralTrace.BolzaTriangleGeometryNormalizer
