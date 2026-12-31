/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.SigmaCharacterMatrices
public import Bolza.SpectralTrace.SigmaCharacterConjugacy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The sign of the axis permutation is the sign in the four-diagonal model. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaCharacterSign

open TauCeti
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeQuarterCovariance (framePerm frameSign)
open NativeOctahedralRowsRepresentation (hqrow)
open BolzaTriangleGeometryIndex (reduceDeck reduceDeck_centralTurn)
open SigmaCharacter SigmaCharacterBasis SigmaCharacterConjugacy SigmaCharacterMatrices

local notation "T" => TriangleGroup 2 3 4
local notation "X" => TriangleGroup.x 2 3 4
local notation "Y" => TriangleGroup.y 2 3 4
local notation "Z" => TriangleGroup.z 2 3 4

private theorem sign_y (f : T →* ℤˣ) : f Y = 1 := by
  have h : f Y ^ 3 = 1 := by rw [← map_pow, TriangleGroup.y_pow, map_one]
  rcases Int.units_eq_one_or (f Y) with he | he
  · exact he
  · rw [he] at h
    have hc := congrArg (fun u : ℤˣ => (u : ℤ)) h
    norm_num at hc

private theorem sign_x {f : T →* ℤˣ} (hz : f Z = -1) : f X = -1 := by
  have h : f Z * f Y * f X = 1 := by
    rw [← map_mul, ← map_mul, TriangleGroup.z_mul_y_mul_x, map_one]
  rw [sign_y f, mul_one] at h
  simpa [hz] using eq_inv_of_mul_eq_one_right h

private theorem diagonal_sign_z : Equiv.Perm.sign (TriangleGroup.octahedralRep Z) = -1 := by
  have hp : (([0, 1, 3, 2] : List (Fin 4)).formPerm) =
      Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 2 := by
    ext i
    fin_cases i <;> decide +kernel
  rw [TriangleGroup.octahedralRep_z, hp]
  norm_num [Equiv.Perm.sign_swap, show (0 : Fin 4) ≠ 1 by decide +kernel,
    show (1 : Fin 4) ≠ 3 by decide +kernel, show (3 : Fin 4) ≠ 2 by decide +kernel]

private theorem axis_sign_z {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N)) :
    Equiv.Perm.sign (axisPerm B Z) = -1 := by
  obtain ⟨_, q, _, hq, hq₄⟩ := NativeDeckLift.exists_native_lifts B
  let u := reduceDeck q⁻¹
  have hu₄ : u ^ 4 = 1 := by
    change reduceDeck q⁻¹ ^ 4 = 1
    rw [← map_pow, inv_pow, hq₄, map_inv, reduceDeck_centralTurn, inv_one]
  have haxis : axisPerm B u = framePerm :=
    axisPerm_of_basisLaw B (hqrow B q hq)
  have hu₂ : u ^ 2 ≠ 1 := by
    intro h
    have hm : (sigmaOctahedral B (u ^ 2)).val = (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
      rw [h, map_one, Matrix.UnitaryGroup.one_val]
    rw [pow_two, map_mul, Matrix.UnitaryGroup.mul_val,
      show (sigmaOctahedral B u).val = quarterMatrix from quarter_entry B q hq] at hm
    have ht := congrArg Matrix.trace hm
    rw [← pow_two, quarterTrace.2.1, Matrix.trace_one] at ht
    norm_num at ht
  let f := Equiv.Perm.sign.comp (axisPerm B)
  have hc := f.map_isConj (conj_z hu₄ hu₂)
  change f Z = -1
  rw [isConj_iff_eq.mp hc]
  change Equiv.Perm.sign (axisPerm B u) = -1
  rw [haxis, sign_quarter_perm, Equiv.Perm.sign_swap (by decide +kernel : (1 : Fin 3) ≠ 2)]

/-- The geometric axis parity and the sign of the canonical S₄ action agree. -/
theorem axis_sign_eq_diagonal_sign {N : Normalization}
    (B : BiholomorphicComparison (octagonQuotient N)) :
    Equiv.Perm.sign.comp (axisPerm B) = Equiv.Perm.sign.comp TriangleGroup.octahedralRep := by
  apply TriangleGroup.hom_ext
  · have hAxis : (Equiv.Perm.sign.comp (axisPerm B)) Z = -1 := by
      simpa only [MonoidHom.comp_apply] using axis_sign_z B
    have hDiagonal : (Equiv.Perm.sign.comp TriangleGroup.octahedralRep) Z = -1 := by
      simpa only [MonoidHom.comp_apply] using diagonal_sign_z
    exact (sign_x hAxis).trans (sign_x hDiagonal).symm
  · exact (sign_y (Equiv.Perm.sign.comp (axisPerm B))).trans
      (sign_y (Equiv.Perm.sign.comp TriangleGroup.octahedralRep)).symm

end Bolza.SpectralTrace.SigmaCharacterSign
