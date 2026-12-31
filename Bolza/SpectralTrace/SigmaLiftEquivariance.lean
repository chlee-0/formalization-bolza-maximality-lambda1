/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SigmaLiftMeasure
import Bolza.SpectralTrace.SigmaLiftForwardValue
import Bolza.SpectralTrace.OrientedTriangleDomainAction
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The forward equivariance of the lifted coordinate vector. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaLiftEquivariance

open MeasureTheory GluedCurve
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport (geometry)
open R2FMetricTransport.Base (BiholomorphicComparison)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open BolzaTriangleGeometryQuotient (deckProjection)
open BolzaTriangleGeometryDeckAction (curveDeckAction curveDeckAction_projection)
open SigmaCharacter (sigmaChar sigmaCharOf)
open SigmaLiftBase
open SigmaLiftMeasure (projection_quasiMeasurePreserving)
open SigmaLiftForwardValue (forward_value)
open ThinPartAmbientCharts (action)
open scoped UpperHalfPlane Matrix BigOperators

local notation "e" => Pi.basisFun ℝ (Fin 3)

variable {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N))
variable (T : Intertwiner B)

/-- The inverse pullback on the surface gives the forward matrix action on the cover. -/
theorem lift_equivariant_of (γ : orientedGroup) :
    letI := action orientedGroup
    (fun z => lift B T (γ • z)) =ᵐ[volume] fun z => (sigmaCharOf B γ).val *ᵥ lift B T z := by
  letI := action orientedGroup
  obtain ⟨p, c, _, hb, hm⟩ := signed_rows B γ
  have h (i : Fin 3) :
      ∀ᵐ x : Space ∂nativeVolume B,
        (T (e i)) (curveDeckAction B (deckProjection γ) x) =
          c i * (T (e (p i))) x := by
    have hf := forward_value B T γ i
    rw [hb i, map_smul] at hf
    exact hf.trans (Lp.coeFn_smul (c i) (T (e (p i))))
  filter_upwards [(projection_quasiMeasurePreserving B).ae (ae_all_iff.mpr h)] with z hz
  funext i
  rw [hm]
  change (↑((T (e i)) ((geometry B).projection ((γ : ℍ ≃ᵢ ℍ) z))) : ℂ) =
    (c i : ℂ) * (↑((T (e (p i))) ((geometry B).projection z)) : ℂ)
  rw [← curveDeckAction_projection B γ z, hz i, Complex.ofReal_mul]

theorem lift_equivariant (T : Intertwiner markedComparison) (γ : orientedGroup) :
    letI := action orientedGroup
    (fun z => lift markedComparison T (γ • z)) =ᵐ[volume]
      fun z => (sigmaChar γ).val *ᵥ lift markedComparison T z :=
  lift_equivariant_of markedComparison T γ

/-- The squared Euclidean norm descends through the full oriented triangle group. -/
theorem lift_sq_invariant (γ : orientedGroup) :
    letI := action orientedGroup
    (fun z => ‖(WithLp.toLp 2 (lift B T (γ • z)) : EuclideanSpace ℂ (Fin 3))‖ ^ 2)
      =ᵐ[volume] fun z => ‖(WithLp.toLp 2 (lift B T z) : EuclideanSpace ℂ (Fin 3))‖ ^ 2 := by
  letI := action orientedGroup
  obtain ⟨p, c, hc, _, hm⟩ := signed_rows B γ
  filter_upwards [lift_equivariant_of B T γ] with z hz
  simp only [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℂ), PiLp.toLp_apply]
  rw [hz]
  simp only [hm, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hc, one_mul]
  exact Equiv.sum_comp p (fun i => ‖lift B T z i‖ ^ 2)

end Bolza.SpectralTrace.SigmaLiftEquivariance
