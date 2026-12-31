/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.SigmaCharacterBasis
public import Bolza.SpectralTrace.BolzaTriangleGeometryCurve
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The sign twist of the geometric octahedral rotation representation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaCharacter

open TauCeti
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeOctahedralRowsRepresentation (rho)
open SigmaCharacterBasis
open BolzaTriangleGeometryNormalizer (orientedGroup)
open BolzaTriangleGeometryIndex (nativeReduction)
open scoped BigOperators ComplexConjugate

local notation "T" => TriangleGroup 2 3 4

variable {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N))

def rhoMatrix : T →* Matrix (Fin 3) (Fin 3) ℂ :=
  Complex.ofRealHom.mapMatrix.toMonoidHom.comp
    ((LinearMap.toMatrixAlgEquiv (Pi.basisFun ℝ (Fin 3))).toMonoidHom.comp (rho B))

theorem rhoMatrix_apply {a : T} {p : Equiv.Perm (Fin 3)} {s : Fin 3 → ℝ}
    (h : BasisLaw B a p s) (i j : Fin 3) :
    rhoMatrix B a i j = if i = p j then (s j : ℂ) else 0 := by
  change (↑(LinearMap.toMatrixAlgEquiv (Pi.basisFun ℝ (Fin 3)) (rho B a) i j) : ℂ) = _
  rw [LinearMap.toMatrixAlgEquiv_apply, h j, Pi.basisFun_repr]
  by_cases hij : i = p j
  · simp [Pi.single_apply, hij]
  · simp [Pi.single_apply, hij, Ne.symm hij]

private theorem rhoMatrix_star (a : T) : star (rhoMatrix B a) = rhoMatrix B a⁻¹ := by
  obtain ⟨p, s, hs, h⟩ := exists_signed_basis B a
  ext i j
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, rhoMatrix_apply B h,
    rhoMatrix_apply B (basisLaw_inv B hs h)]
  by_cases hij : i = p⁻¹ j
  · subst i
    simp
  · have hji : j ≠ p i := fun he => hij (by rw [he]; exact (p.symm_apply_apply i).symm)
    change i ≠ p.symm j at hij
    simp [hij, hji]

/-- The scalar sign of the unoriented axis permutation of the rotation. -/
def axisSign : T →* ℂ :=
  (Int.castRingHom ℂ).toMonoidHom.comp
    ((Units.coeHom ℤ).comp (Equiv.Perm.sign.comp (axisPerm B)))

theorem axisSign_cases (a : T) : axisSign B a = 1 ∨ axisSign B a = -1 := by
  change (((Equiv.Perm.sign (axisPerm B a) : ℤˣ) : ℤ) : ℂ) = 1 ∨
    (((Equiv.Perm.sign (axisPerm B a) : ℤˣ) : ℤ) : ℂ) = -1
  rcases Int.units_eq_one_or (Equiv.Perm.sign (axisPerm B a)) with h | h
  · left
    simp [h]
  · right
    simp [h]

def sigmaOctahedral : T →* Matrix.unitaryGroup (Fin 3) ℂ where
  toFun a := ⟨axisSign B a • rhoMatrix B a, by
    have hu : rhoMatrix B a * star (rhoMatrix B a) = 1 := by
      rw [rhoMatrix_star B, ← map_mul, mul_inv_cancel, map_one]
    apply Matrix.mem_unitaryGroup_iff.mpr
    rcases axisSign_cases B a with h | h <;> simp [h, hu]⟩
  map_one' := by
    apply Subtype.ext
    simp only [Matrix.UnitaryGroup.one_val, map_one, one_smul]
  map_mul' a b := by
    apply Subtype.ext
    change axisSign B (a * b) • rhoMatrix B (a * b) =
      (axisSign B a • rhoMatrix B a) * (axisSign B b • rhoMatrix B b)
    simp only [map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm (axisSign B b) (axisSign B a)]

/-- The actual octahedral sign twist pulled back to the oriented triangle group. -/
def sigmaCharOf (B' : BiholomorphicComparison (octagonQuotient N)) :
    orientedGroup →* Matrix.unitaryGroup (Fin 3) ℂ :=
  (sigmaOctahedral B').comp nativeReduction

theorem trace_sigmaOctahedral {a : T} {p : Equiv.Perm (Fin 3)} {s : Fin 3 → ℝ}
    (h : BasisLaw B a p s) :
    Matrix.trace (sigmaOctahedral B a).val =
      axisSign B a * ∑ j : Fin 3, if j = p j then (s j : ℂ) else 0 := by
  change Matrix.trace (axisSign B a • rhoMatrix B a) = _
  rw [Matrix.trace_smul, smul_eq_mul]
  simp only [Matrix.trace, Matrix.diag_apply, rhoMatrix_apply B h]

/-- Use the existing marked comparison to fix the geometric coordinate model. -/
def sigmaChar : orientedGroup →* Matrix.unitaryGroup (Fin 3) ℂ :=
  sigmaCharOf (Classical.choice
    BolzaTriangleGeometryCurve.exists_marked_biholomorphicComparison.choose_spec)

end Bolza.SpectralTrace.SigmaCharacter
