/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.SigmaCharacter
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Three signed coordinate matrices obtained from the checked geometric lifts. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaCharacterMatrices

open TauCeti GeneratorTransport
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeTraceCovariance (axes trialSign)
open NativeQuarterCovariance (framePerm frameSign)
open BolzaTriangleGeometryQuotient (deckQuotient)
open BolzaTriangleGeometryIndex (reduceDeck)
open BolzaTriangleGeometryDeckAction (curveDeckAction)
open NativeOctahedralRowsRepresentation (hgen hqrow)
open SigmaCharacterBasis SigmaCharacter
open scoped Matrix BigOperators

local notation "T" => TriangleGroup 2 3 4
local notation "M" => Matrix (Fin 3) (Fin 3) ℂ

variable {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N))

def quarterMatrix : M := !![-1, 0, 0; 0, 0, -1; 0, 1, 0]
def cycleMatrix : M := !![0, 1, 0; 0, 0, 1; 1, 0, 0]
def reciprocalMatrix : M := !![-1, 0, 0; 0, 1, 0; 0, 0, -1]

private theorem sign_cycle_perm :
    axes .cycle = Equiv.swap 0 1 * Equiv.swap 0 2 := by
  ext i
  fin_cases i <;> decide +kernel

theorem sign_quarter_perm : framePerm = Equiv.swap 1 2 := by
  ext i
  fin_cases i <;> decide +kernel

theorem cycle_axis (a : deckQuotient) (ha : curveDeckAction B a = Generator.cycle.homeomorph) :
    axisPerm B (reduceDeck a⁻¹) = axes .cycle :=
  axisPerm_of_basisLaw B (hgen B .cycle a ha)

theorem quarter_entry (q : deckQuotient) (hq : curveDeckAction B q = GlobalQuarter.homeomorph) :
    (sigmaOctahedral B (reduceDeck q⁻¹)).val = quarterMatrix := by
  have h : BasisLaw B (reduceDeck q⁻¹) framePerm frameSign := hqrow B q hq
  have hsign : axisSign B (reduceDeck q⁻¹) = -1 := by
    change (((Equiv.Perm.sign (axisPerm B (reduceDeck q⁻¹))) : ℤ) : ℂ) = -1
    rw [axisPerm_of_basisLaw B h, sign_quarter_perm,
      Equiv.Perm.sign_swap (by decide +kernel : (1 : Fin 3) ≠ 2)] <;> norm_num
  ext i j
  change axisSign B (reduceDeck q⁻¹) * rhoMatrix B (reduceDeck q⁻¹) i j = _
  rw [hsign, rhoMatrix_apply B h]
  fin_cases i <;> fin_cases j <;> norm_num [frameSign, framePerm, quarterMatrix]

theorem cycle_entry (a : deckQuotient) (ha : curveDeckAction B a = Generator.cycle.homeomorph) :
    (sigmaOctahedral B (reduceDeck a⁻¹)).val = cycleMatrix := by
  have h : BasisLaw B (reduceDeck a⁻¹) (axes .cycle) (trialSign .cycle) := hgen B .cycle a ha
  have hsign : axisSign B (reduceDeck a⁻¹) = 1 := by
    change (((Equiv.Perm.sign (axisPerm B (reduceDeck a⁻¹))) : ℤ) : ℂ) = 1
    rw [cycle_axis B a ha, sign_cycle_perm, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap (by decide +kernel : (0 : Fin 3) ≠ 1),
      Equiv.Perm.sign_swap (by decide +kernel : (0 : Fin 3) ≠ 2)] <;> norm_num
  ext i j
  change axisSign B (reduceDeck a⁻¹) * rhoMatrix B (reduceDeck a⁻¹) i j = _
  rw [hsign, rhoMatrix_apply B h]
  fin_cases i <;> fin_cases j <;> norm_num [trialSign, axes, SphereGeneratorAction.matrix,
    Octahedral.cycle, cycleMatrix]

theorem reciprocal_entry (a : deckQuotient)
    (ha : curveDeckAction B a = Generator.reciprocal.homeomorph) :
    (sigmaOctahedral B (reduceDeck a⁻¹)).val = reciprocalMatrix := by
  have h : BasisLaw B (reduceDeck a⁻¹) (axes .reciprocal) (trialSign .reciprocal) :=
    hgen B .reciprocal a ha
  have hsign : axisSign B (reduceDeck a⁻¹) = 1 := by
    change (((Equiv.Perm.sign (axisPerm B (reduceDeck a⁻¹))) : ℤ) : ℂ) = 1
    rw [axisPerm_of_basisLaw B h, show axes .reciprocal = 1 from rfl, map_one] <;> norm_num
  ext i j
  change axisSign B (reduceDeck a⁻¹) * rhoMatrix B (reduceDeck a⁻¹) i j = _
  rw [hsign, rhoMatrix_apply B h]
  fin_cases i <;> fin_cases j <;> norm_num [trialSign, axes, SphereGeneratorAction.matrix,
    Octahedral.turnX, reciprocalMatrix]

theorem quarterTrace : Matrix.trace (quarterMatrix ^ 1) = -1 ∧
    Matrix.trace (quarterMatrix ^ 2) = -1 ∧ Matrix.trace (quarterMatrix ^ 3) = -1 := by
  norm_num [quarterMatrix, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three,
    pow_succ, Matrix.mul_apply, Matrix.one_apply]

theorem cycleTrace : Matrix.trace (cycleMatrix ^ 1) = 0 ∧ Matrix.trace (cycleMatrix ^ 2) = 0 := by
  norm_num [cycleMatrix, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three,
    pow_succ, Matrix.mul_apply, Matrix.one_apply]

theorem halfTurnTrace : Matrix.trace (quarterMatrix * reciprocalMatrix) = 1 := by
  norm_num [quarterMatrix, reciprocalMatrix, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three,
    Matrix.mul_apply]

end Bolza.SpectralTrace.SigmaCharacterMatrices
