/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SigmaCharacter

/-! The geometric rotation representation as a unitary representation of the triangle group. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.RhoCharacter

open TauCeti
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open BolzaTriangleGeometryIndex (nativeReduction)
open SigmaCharacter (rhoMatrix rhoMatrix_apply axisSign sigmaOctahedral)
open SigmaCharacterBasis (exists_signed_basis basisLaw_inv)
open scoped ComplexConjugate

variable {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N))

private theorem rhoMatrix_star (a : TriangleGroup 2 3 4) :
    star (rhoMatrix B a) = rhoMatrix B a⁻¹ := by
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

def rhoOctahedral : TriangleGroup 2 3 4 →* Matrix.unitaryGroup (Fin 3) ℂ where
  toFun a := ⟨rhoMatrix B a, Matrix.mem_unitaryGroup_iff.mpr (by
    rw [rhoMatrix_star B, ← map_mul, mul_inv_cancel, map_one])⟩
  map_one' := Subtype.ext (map_one (rhoMatrix B))
  map_mul' a b := Subtype.ext (map_mul (rhoMatrix B) a b)

def rhoCharOf : orientedGroup →* Matrix.unitaryGroup (Fin 3) ℂ :=
  (rhoOctahedral B).comp nativeReduction

def rhoChar : orientedGroup →* Matrix.unitaryGroup (Fin 3) ℂ :=
  rhoCharOf (Classical.choice
    BolzaTriangleGeometryCurve.exists_marked_biholomorphicComparison.choose_spec)

theorem twist_trace (a : TriangleGroup 2 3 4) :
    Matrix.trace (sigmaOctahedral B a).val = axisSign B a * Matrix.trace (rhoOctahedral B a).val := by
  change Matrix.trace (axisSign B a • rhoMatrix B a) = _
  rw [Matrix.trace_smul, smul_eq_mul] <;> rfl

end Bolza.SpectralTrace.RhoCharacter
