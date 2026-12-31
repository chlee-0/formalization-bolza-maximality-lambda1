/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SigmaLiftMeasure
import Bolza.SpectralTrace.RhoLiftForwardValue
import Bolza.SpectralTrace.RhoCharacter
import Bolza.SpectralTrace.OrientedTriangleDomainAction
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The forward equivariance of the lifted coordinate vector. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.RhoLiftEquivariance

open MeasureTheory GluedCurve
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport (geometry)
open R2FMetricTransport.Base (BiholomorphicComparison)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open BolzaTriangleGeometryQuotient (deckProjection)
open BolzaTriangleGeometryDeckAction (curveDeckAction curveDeckAction_projection)
open RhoCharacter (rhoChar rhoCharOf)
open SigmaCharacter (rhoMatrix rhoMatrix_apply)
open SigmaCharacterBasis (BasisLaw exists_signed_basis basisLaw_inv)
open NativeOctahedralRowsRepresentation (rho)
open BolzaTriangleGeometryIndex (nativeReduction)
open RhoLiftBase
open SigmaLiftBase (nativeVolume markedComparison)
open SigmaLiftMeasure (projection_quasiMeasurePreserving)
open RhoLiftForwardValue (forward_value)
open ThinPartAmbientCharts (action)
open scoped UpperHalfPlane Matrix BigOperators

local notation "e" => Pi.basisFun ℝ (Fin 3)

variable {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N))
variable (T : Intertwiner B)

private theorem signed_mulVec (γ : orientedGroup) {p : Equiv.Perm (Fin 3)} {s : Fin 3 → ℝ}
    (h : BasisLaw B (nativeReduction γ) p s) (v : Fin 3 → ℂ) (i : Fin 3) :
    ((rhoCharOf B γ).val *ᵥ v) i = (s (p.symm i) : ℂ) * v (p.symm i) := by
  classical
  change (∑ j, rhoMatrix B (nativeReduction γ) i j * v j) = _
  rw [Finset.sum_eq_single (p.symm i)]
  · rw [rhoMatrix_apply B h, p.apply_symm_apply, if_pos rfl]
  · intro j _ hj
    have hij : i ≠ p j := fun he => hj (p.injective (he.symm.trans (p.apply_symm_apply i).symm))
    rw [rhoMatrix_apply B h, if_neg hij, zero_mul]
  · simp

theorem ae_real_rows (γ : orientedGroup) :
    letI := action orientedGroup
    ∃ (p : Equiv.Perm (Fin 3)) (c : Fin 3 → ℝ), (∀ i, c i ^ 2 = 1) ∧
      (∀ v i, ((rhoCharOf B γ).val *ᵥ v) i = (c i : ℂ) * v (p i)) ∧
      ∀ T : Intertwiner B, ∀ᵐ z ∂volume, ∀ i,
        (T (e i)) ((geometry B).projection (γ • z)) =
          c i * (T (e (p i))) ((geometry B).projection z) := by
  letI := action orientedGroup
  obtain ⟨p, s, hs, h⟩ := exists_signed_basis B (nativeReduction γ)
  refine ⟨p.symm, fun i => s (p.symm i), fun i => hs (p.symm i), signed_mulVec B γ h, ?_⟩
  intro T
  have ha (i : Fin 3) :
      ∀ᵐ x : Space ∂nativeVolume B,
        (T (e i)) (curveDeckAction B (deckProjection γ) x) =
          s (p.symm i) * (T (e (p.symm i))) x := by
    have hf := forward_value B T γ i
    rw [basisLaw_inv B hs h i, map_smul] at hf
    exact hf.trans (Lp.coeFn_smul (s (p.symm i)) (T (e (p.symm i))))
  filter_upwards [(projection_quasiMeasurePreserving B).ae (ae_all_iff.mpr ha)] with z hz i
  change (T (e i)) ((geometry B).projection ((γ : ℍ ≃ᵢ ℍ) z)) = _
  rw [← curveDeckAction_projection B γ z]
  exact hz i

/-- The inverse pullback on the surface gives the forward matrix action on the cover. -/
theorem lift_equivariant_of (γ : orientedGroup) :
    letI := action orientedGroup
    (fun z => lift B T (γ • z)) =ᵐ[volume] fun z => (rhoCharOf B γ).val *ᵥ lift B T z := by
  letI := action orientedGroup
  obtain ⟨p, c, _, hm, ha⟩ := ae_real_rows B γ
  filter_upwards [ha T] with z hz
  funext i
  rw [hm]
  change ((T (e i)) ((geometry B).projection (γ • z)) : ℂ) =
    (c i : ℂ) * ((T (e (p i))) ((geometry B).projection z) : ℂ)
  rw [hz i, Complex.ofReal_mul]

theorem lift_equivariant (T : Intertwiner markedComparison) (γ : orientedGroup) :
    letI := action orientedGroup
    (fun z => lift markedComparison T (γ • z)) =ᵐ[volume]
      fun z => (rhoChar γ).val *ᵥ lift markedComparison T z :=
  lift_equivariant_of markedComparison T γ

end Bolza.SpectralTrace.RhoLiftEquivariance
