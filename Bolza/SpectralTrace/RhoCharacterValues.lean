/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.RhoCharacter
import Bolza.SpectralTrace.SigmaCharacterSign
import Bolza.SpectralTrace.SigmaCharacterValues
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Trace values for the geometric rotation representation at the cone powers. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.RhoCharacterValues

open TauCeti GeneratorTransport
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open BolzaTriangleGeometryIndex
open SigmaCapClassesElliptic (coneRotation)
open SigmaCharacter
open RhoCharacter

local notation "X" => TriangleGroup.x 2 3 4
local notation "Y" => TriangleGroup.y 2 3 4
local notation "Z" => TriangleGroup.z 2 3 4
local notation "Bₘ" => Classical.choice
  BolzaTriangleGeometryCurve.exists_marked_biholomorphicComparison.choose_spec

variable {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N))

private theorem axisSign_ne_zero (a : TriangleGroup 2 3 4) : axisSign B a ≠ 0 := by
  rcases axisSign_cases B a with h | h <;> rw [h] <;> norm_num

private theorem sign_z : axisSign B Z = -1 := by
  have h := DFunLike.congr_fun (SigmaCharacterSign.axis_sign_eq_diagonal_sign B) Z
  have hp : (([0, 1, 3, 2] : List (Fin 4)).formPerm) =
      Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 2 := by
    ext i
    fin_cases i <;> decide +kernel
  change Equiv.Perm.sign (SigmaCharacterBasis.axisPerm B Z) =
    Equiv.Perm.sign (TriangleGroup.octahedralRep Z) at h
  change (((Equiv.Perm.sign (SigmaCharacterBasis.axisPerm B Z) : ℤˣ) : ℤ) : ℂ) = -1
  rw [h, TriangleGroup.octahedralRep_z, hp]
  norm_num [Equiv.Perm.sign_swap, show (0 : Fin 4) ≠ 1 by decide +kernel,
    show (1 : Fin 4) ≠ 3 by decide +kernel, show (3 : Fin 4) ≠ 2 by decide +kernel]

private theorem sign_x : axisSign B X = -1 := by
  have hy : axisSign B Y ^ 3 = 1 := by rw [← map_pow, TriangleGroup.y_pow, map_one]
  have hy' : axisSign B Y = 1 := by
    rcases axisSign_cases B Y with h | h
    · exact h
    · rw [h] at hy
      norm_num at hy
  have hx : axisSign B Z * axisSign B Y * axisSign B X = 1 := by
    rw [← map_mul, ← map_mul, TriangleGroup.z_mul_y_mul_x, map_one]
  rw [sign_z B, hy'] at hx
  linear_combination -hx

theorem reduced_trace_table :
    Matrix.trace (rhoOctahedral B X).val = -1 ∧
    (Matrix.trace (rhoOctahedral B Y).val = 0 ∧ Matrix.trace (rhoOctahedral B (Y ^ 2)).val = 0) ∧
    (Matrix.trace (rhoOctahedral B Z).val = 1 ∧ Matrix.trace (rhoOctahedral B (Z ^ 2)).val = -1 ∧
      Matrix.trace (rhoOctahedral B (Z ^ 3)).val = 1) := by
  obtain ⟨hx, ⟨hy, hy₂⟩, ⟨hz, hz₂, hz₃⟩⟩ := SigmaCharacterValues.reduced_trace_table B
  have hsign (n : ℕ) : axisSign B (Z ^ n) = (-1 : ℂ) ^ n := by rw [map_pow, sign_z]
  simp only [SigmaCharacterValues.char, twist_trace, sign_x, sign_z, hsign] at hx hy hy₂ hz hz₂ hz₃
  rw [map_pow (axisSign B)] at hy₂
  refine ⟨by linear_combination -hx, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact (mul_eq_zero.mp hy).resolve_left (axisSign_ne_zero B Y)
  · exact (mul_eq_zero.mp hy₂).resolve_left (pow_ne_zero 2 (axisSign_ne_zero B Y))
  · linear_combination -hz
  · linear_combination hz₂
  · linear_combination -hz₃

private theorem sign_cone_two : axisSign Bₘ (nativeReduction (coneRotation 2)) = -1 := by
  have hx : nativeReduction (coneRotation 2) = X⁻¹ :=
    (nativeReduction_apply _).trans reduction_Z
  rw [hx, map_inv, sign_x]
  norm_num

private theorem sign_cone_eight : axisSign Bₘ (nativeReduction (coneRotation 0)) = -1 := by
  have hz : nativeReduction (coneRotation 0) = Z⁻¹ :=
    (nativeReduction_apply _).trans reduction_X
  rw [hz, map_inv, sign_z]
  norm_num

private theorem twist (γ : BolzaTriangleGeometryNormalizer.orientedGroup) :
    Matrix.trace (sigmaChar γ).val =
      axisSign Bₘ (nativeReduction γ) * Matrix.trace (rhoChar γ).val :=
  twist_trace Bₘ (nativeReduction γ)

theorem trace_cone_two : Matrix.trace (rhoChar (coneRotation 2)).val = -1 := by
  have h := SigmaCharacterValues.trace_cone_two
  rw [twist, sign_cone_two] at h
  linear_combination -h

theorem trace_cone_three (n : Fin 2) :
    Matrix.trace (rhoChar (coneRotation 1 ^ (n.val + 1))).val = 0 := by
  have h := SigmaCharacterValues.trace_cone_three n
  rw [twist] at h
  exact (mul_eq_zero.mp h).resolve_left (axisSign_ne_zero Bₘ _)

theorem trace_cone_eight (n : Fin 8) :
    Matrix.trace (rhoChar (coneRotation 0 ^ n.val)).val =
      if n = 0 ∨ n = 4 then 3 else -((-1 : ℂ) ^ n.val) := by
  have h := SigmaCharacterValues.trace_cone_eight n
  rw [twist, map_pow nativeReduction, map_pow (axisSign Bₘ), sign_cone_eight] at h
  fin_cases n <;> norm_num at h ⊢ <;> first | exact h | linear_combination -h

end Bolza.SpectralTrace.RhoCharacterValues
