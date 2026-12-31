/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.ShortDisplacementScalars
public import Bolza.SpectralTrace.ShortDisplacementWord
public import Bolza.SpectralTrace.BolzaTriangleGeometryNormalizer
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.ShortDisplacementNativeModel

open scoped UpperHalfPlane MatrixGroups
open Matrix.SpecialLinearGroup
open BolzaTriangleGeometryBase
open BolzaTriangleGeometryNormalizer (orientedGroup)
open Bolza.R2AOctagonGenerators.MatrixBase (R rotation theta coe_rotation)
open Bolza.R2EOctagonBelyiSide.Action (r r_pow_eight)
open ThinPartUniformizingAction (nativeSL2)
open ShortDisplacementScalars ShortDisplacementWord

private theorem centre_trace :
    Matrix.trace (R : Mat ℝ) = c := by
  rw [R, coe_rotation, Matrix.trace_fin_two_of, theta, Real.cos_pi_div_eight]
  change Real.sqrt (2 + s) / 2 + Real.sqrt (2 + s) / 2 = Real.sqrt (2 + s)
  ring

private theorem joint_trace :
    Matrix.trace ((edgeHalfTurn : Mat ℝ) * (R : Mat ℝ)) = 1 := by
  rw [coe_edgeHalfTurn, R, coe_rotation, Matrix.mul_fin_two, Matrix.trace_fin_two_of]
  linear_combination height_sum_mul_sin

/-- The real model is in the literal coordinates of the Bolza triangle. -/
def nativeModel : Model ℝ :=
  modelOfTraces s c (edgeHalfTurn : Mat ℝ) (R : Mat ℝ)
    (by simpa only [pow_two] using c_sq) edgeHalfTurn.det_coe R.det_coe
    (by simp [Matrix.trace_fin_two_of]) (by exact centre_trace) (by exact joint_trace)

private def matrixCoe : SL(2, ℝ) →* Mat ℝ where
  toFun g := (g : Mat ℝ)
  map_one' := rfl
  map_mul' _ _ := rfl

def liftWord (w : List Bool) : SL(2, ℝ) := word edgeHalfTurn R w

theorem coe_liftWord (w : List Bool) :
    (liftWord w : Mat ℝ) = word nativeModel.A nativeModel.B w :=
  map_word matrixCoe edgeHalfTurn R w

local notation "E" => edgeMotion
local notation "T" => Bolza.R2EOctagonBelyiSide.Action.rotation

private theorem rotation_word_power (n : ℕ) : word E T (List.replicate n true) = T ^ n := by
  induction n with
  | zero => simp [word]
  | succ n ih => simp [List.replicate_succ, word, ih, pow_succ]

private theorem rotation_inv_word : ∃ w : List Bool, word E T w = T⁻¹ := by
  have h8 : T ^ 8 = 1 :=
    congrArg (fun g : Bolza.R2EOctagonBelyiSide.Action.triangleGroup => (g : ℍ ≃ᵢ ℍ)) r_pow_eight
  refine ⟨List.replicate 7 true, eq_inv_of_mul_eq_one_right ?_⟩
  rw [rotation_word_power, ← pow_succ']
  exact h8

private theorem edge_inv_word : ∃ w : List Bool, word E T w = E⁻¹ :=
  ⟨[false], eq_inv_of_mul_eq_one_right (by simpa [word, pow_two] using edgeMotion_sq)⟩

private theorem inverse_word (w : List Bool) :
    ∃ v : List Bool, word E T v = (word E T w)⁻¹ := by
  induction w with
  | nil => exact ⟨[], by simp [word]⟩
  | cons k w ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨u, hu⟩ : ∃ u : List Bool, word E T u = (if k then T else E)⁻¹ := by
      cases k
      · exact edge_inv_word
      · exact rotation_inv_word
    exact ⟨v ++ u, by rw [word_append, hv, hu, word, mul_inv_rev]⟩

private theorem oriented_exists_word (γ : orientedGroup) :
    ∃ w : List Bool, word E T w = (γ : ℍ ≃ᵢ ℍ) := by
  have hm : (γ : ℍ ≃ᵢ ℍ) ∈ Subgroup.closure ({E, T} : Set (ℍ ≃ᵢ ℍ)) := γ.property
  refine Subgroup.closure_induction (p := fun g _ => ∃ w : List Bool, word E T w = g)
    ?_ ⟨[], rfl⟩ ?_ ?_ hm
  · intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact ⟨[false], by simp [word]⟩
    · exact ⟨[true], by simp [word]⟩
  · rintro g h _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
    exact ⟨w ++ v, word_append E T w v⟩
  · rintro g _ ⟨w, rfl⟩
    exact inverse_word w

/-- Every orientation-preserving deck motion has a lift given by the two actual matrices. -/
theorem exists_native_word (γ : orientedGroup) :
    ∃ w : List Bool, nativeSL2 (liftWord w) = (γ : ℍ ≃ᵢ ℍ) := by
  obtain ⟨w, hw⟩ := oriented_exists_word γ
  exact ⟨w, (map_word nativeSL2 edgeHalfTurn R w).trans hw⟩

end Bolza.SpectralTrace.ShortDisplacementNativeModel
