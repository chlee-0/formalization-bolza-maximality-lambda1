/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.SigmaCharacterSign
public import Bolza.SpectralTrace.NativeDeckLiftVolume
public import Bolza.SpectralTrace.NativeSectorEquivarianceL2
public import Mathlib.RepresentationTheory.Intertwining
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The real sign twist and the coordinate functions of a native intertwiner. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaLiftBase

open TauCeti GluedCurve MeasureTheory
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport (geometry)
open R2FMetricTransport.Base (BiholomorphicComparison)
open BolzaTriangleGeometryIndex (reduceDeck nativeReduction)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open BolzaTriangleGeometryDeckAction (curveDeckAction)
open NativeDeckLiftVolume (deck_measurePreserving)
open NativeSectorEquivarianceL2 (inversePullback)
open NativeOctahedralRowsRepresentation (rho)
open SigmaCharacter SigmaCharacterBasis
open scoped UpperHalfPlane ENNReal Matrix BigOperators

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "O" => TriangleGroup 2 3 4
local notation "e" => Pi.basisFun ℝ (Fin 3)

variable {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N))

/-- The sign of the canonical permutation of the four diagonals. -/
def realSign : O →* ℝ :=
  (Int.castRingHom ℝ).toMonoidHom.comp
    ((Units.coeHom ℤ).comp (Equiv.Perm.sign.comp TriangleGroup.octahedralRep))

/-- The actual octahedral rotation representation tensored by the sign of the S₄ action. -/
def sigmaRep : Representation ℝ O (Fin 3 → ℝ) where
  toFun a := realSign a • rho B a
  map_one' := by simp only [map_one, one_smul]
  map_mul' a b := by
    apply LinearMap.ext
    intro v
    simp only [map_mul, Module.End.mul_apply, LinearMap.smul_apply, map_smul, smul_smul]
    rw [mul_comm (realSign a) (realSign b)]

private theorem realSign_cast (a : O) : (realSign a : ℂ) = axisSign B a := by
  have h := DFunLike.congr_fun (SigmaCharacterSign.axis_sign_eq_diagonal_sign B) a
  change Equiv.Perm.sign (axisPerm B a) = Equiv.Perm.sign (TriangleGroup.octahedralRep a) at h
  change ((((Equiv.Perm.sign (TriangleGroup.octahedralRep a) : ℤˣ) : ℤ) : ℝ) : ℂ) =
    (((Equiv.Perm.sign (axisPerm B a) : ℤˣ) : ℤ) : ℂ)
  rw [h, Complex.ofReal_intCast]

/-- Complexification in the signed coordinate basis of the comparison. -/
theorem sigmaChar_eq_of (γ : orientedGroup) :
    Complex.ofRealHom.mapMatrix (LinearMap.toMatrixAlgEquiv e (sigmaRep B (nativeReduction γ))) =
      (sigmaCharOf B γ).val := by
  ext i j
  let a := nativeReduction γ
  change (↑(LinearMap.toMatrixAlgEquiv e (realSign a • rho B a) i j) : ℂ) =
    axisSign B a * (↑(LinearMap.toMatrixAlgEquiv e (rho B a) i j) : ℂ)
  simp only [LinearMap.toMatrixAlgEquiv_apply, LinearMap.smul_apply, Pi.basisFun_repr,
    Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, realSign_cast B]

private theorem realSign_cases (a : O) : realSign a = 1 ∨ realSign a = -1 := by
  change (((Equiv.Perm.sign (TriangleGroup.octahedralRep a) : ℤˣ) : ℤ) : ℝ) = 1 ∨
    (((Equiv.Perm.sign (TriangleGroup.octahedralRep a) : ℤˣ) : ℤ) : ℝ) = -1
  rcases Int.units_eq_one_or (Equiv.Perm.sign (TriangleGroup.octahedralRep a)) with h | h
  · left
    simp [h]
  · right
    simp [h]

private theorem realSign_inv (a : O) : realSign a⁻¹ = realSign a := by
  have hm : realSign a * realSign a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rcases realSign_cases a with h | h
  · rw [h, one_mul] at hm
    rw [h, hm]
  · rw [h, neg_one_mul] at hm
    rw [h]
    simpa only [neg_neg] using congrArg (fun x : ℝ => -x) hm

private theorem signed_mulVec (γ : orientedGroup) {p : Equiv.Perm (Fin 3)} {s : Fin 3 → ℝ}
    (h : BasisLaw B (nativeReduction γ) p s) (v : Fin 3 → ℂ) (i : Fin 3) :
    ((sigmaCharOf B γ).val *ᵥ v) i =
      ((realSign (nativeReduction γ) * s (p.symm i) : ℝ) : ℂ) * v (p.symm i) := by
  classical
  let a := nativeReduction γ
  change (∑ j, (axisSign B a * rhoMatrix B a i j) * v j) = _
  rw [Finset.sum_eq_single (p.symm i)]
  · rw [rhoMatrix_apply B h, p.apply_symm_apply, if_pos rfl, Complex.ofReal_mul, realSign_cast B]
  · intro j _ hj
    have hij : i ≠ p j := fun he => hj (p.injective (he.symm.trans (p.apply_symm_apply i).symm))
    rw [rhoMatrix_apply B h, if_neg hij, mul_zero, zero_mul]
  · simp

/-- The inverse acts on basis columns by the same signed permutation as the forward matrix
acts on coordinate rows. -/
theorem signed_rows (γ : orientedGroup) :
    ∃ (p : Equiv.Perm (Fin 3)) (c : Fin 3 → ℝ), (∀ i, c i ^ 2 = 1) ∧
      (∀ i, sigmaRep B (nativeReduction γ)⁻¹ (e i) = c i • e (p i)) ∧
      (∀ (v : Fin 3 → ℂ) i, ((sigmaCharOf B γ).val *ᵥ v) i = (c i : ℂ) * v (p i)) := by
  let a := nativeReduction γ
  obtain ⟨p, s, hs, h⟩ := exists_signed_basis B a
  refine ⟨p.symm, (fun i => realSign a * s (p.symm i)), ?_, ?_, signed_mulVec B γ h⟩
  · intro i
    rw [mul_pow, hs, mul_one]
    rcases realSign_cases a with hsign | hsign <;> simp [hsign]
  · intro i
    change realSign a⁻¹ • rho B a⁻¹ (e i) = (realSign a * s (p.symm i)) • e (p.symm i)
    rw [basisLaw_inv B hs h i, realSign_inv, smul_smul] <;> rfl

/-- The exact marked comparison selected by the character in DL7. -/
abbrev markedNormalization : Normalization :=
  BolzaTriangleGeometryCurve.exists_marked_biholomorphicComparison.choose

abbrev markedComparison : BiholomorphicComparison (octagonQuotient markedNormalization) :=
  Classical.choice BolzaTriangleGeometryCurve.exists_marked_biholomorphicComparison.choose_spec

theorem sigmaChar_eq (γ : orientedGroup) :
    Complex.ofRealHom.mapMatrix
        (LinearMap.toMatrixAlgEquiv e (sigmaRep markedComparison (nativeReduction γ))) =
      (sigmaChar γ).val :=
  sigmaChar_eq_of markedComparison γ

/-- The native Gram measure on the same marked curve as the action. -/
abbrev nativeVolume : Measure Space := by
  let G := geometry B
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  exact ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient

/-- An intertwining linear map in the sense used by `intertwinerSpan`. -/
abbrev Intertwiner :=
  Representation.IntertwiningMap ((sigmaRep B).comp reduceDeck)
    (inversePullback (nativeVolume B) (curveDeckAction B) (deck_measurePreserving B) ℝ)

/-- Pull the chosen representatives of the three basis images up to the cover. -/
def lift (T : Intertwiner B) (z : ℍ) (i : Fin 3) : ℂ :=
  (T (e i)) ((geometry B).projection z)

end Bolza.SpectralTrace.SigmaLiftBase
