/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.RhoLiftRegularity
import Bolza.SpectralTrace.RhoLiftInner
import Bolza.SpectralTrace.SigmaExclusionEquivariance

/-! Smooth equivariant representatives of the canonically normalized lifts. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.RhoLiftMode

open MeasureTheory
open BolzaTriangleGeometry (orientedFundamentalPolygon)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open ThinPartAmbientCharts (action)
open RhoCharacter (rhoChar)
open RhoLiftBase (Intertwiner lift)
open SigmaLiftBase (markedComparison)
open RhoLiftL2 (liftL2 liftL2_ae)
open RhoLiftInner (liftL2_ne_zero inner_liftL2)
open R2FMetricTransport (geometry)
open EigenRegularityCoordinates (coordinateLift)
open EigenRegularityInterior (LocalWeakData)
open EigenfunctionMultiplierDisk (upperCoordinates)
open scoped UpperHalfPlane Matrix InnerProductSpace BigOperators

local notation "F" => orientedFundamentalPolygon
local notation "B" => markedComparison
local notation "b" => Pi.basisFun ℝ (Fin 3)

def normalized (T : Intertwiner B) : SigmaModeDomainBase.DomainL2 F (Fin 3) :=
  (↑(‖liftL2 B T‖⁻¹) : ℂ) • liftL2 B T

theorem norm_normalized (T : Intertwiner B) (hT : T ≠ 0) : ‖normalized T‖ = 1 := by
  have hp := norm_pos_iff.mpr (liftL2_ne_zero B T hT)
  rw [normalized, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
  exact inv_mul_cancel₀ hp.ne'

theorem inner_normalized_eq_zero (T U : Intertwiner B)
    (horth : ∀ i : Fin 3, inner ℝ (T (b i)) (U (b i)) = 0) :
    inner ℂ (normalized T) (normalized U) = 0 := by
  simp only [normalized, inner_smul_left, inner_smul_right, inner_liftL2,
    horth, Finset.sum_const_zero, mul_zero, Complex.ofReal_zero]

private theorem equivariance_of_ae_scaled_lift
    (T : Intertwiner markedComparison) (c : ℝ)
    (u : ℍ → Fin 3 → ℂ) (hu : Continuous u)
    (hrep : u =ᵐ[volume] fun z i => (c : ℂ) * lift markedComparison T z i) :
    letI := action orientedGroup
    ∀ γ z, u (γ • z) = (rhoChar γ).val *ᵥ u z := by
  letI := action orientedGroup
  intro γ
  apply SigmaExclusionEquivariance.pointwise_equivariance rhoChar u hu γ
  have hmove := OrientedTriangleDomainAction.oriented_measurePreserving γ
  filter_upwards [hmove.quasiMeasurePreserving.ae hrep, hrep,
    RhoLiftEquivariance.lift_equivariant T γ] with z hzmove hz hzequiv
  change u (γ • z) = (c : ℂ) • lift markedComparison T (γ • z) at hzmove
  change u z = (c : ℂ) • lift markedComparison T z at hz
  change lift markedComparison T (γ • z) = (rhoChar γ).val *ᵥ lift markedComparison T z at hzequiv
  rw [hzmove, hz, hzequiv, Matrix.mulVec_smul]

theorem exists_smooth_mode (T : Intertwiner B) (e : ℝ)
    (hreg : ∀ i, LocalWeakData e (coordinateLift (fun z => (T (b i)) ((geometry B).projection z)))) :
    letI := action orientedGroup
    ∃ u : ℍ → Fin 3 → ℂ,
      (∀ γ z, u (γ • z) = (rhoChar γ).val *ᵥ u z) ∧
      (∀ i, ContDiffOn ℝ 2 (upperCoordinates (fun z => u z i)) UpperHalfPlane.upperHalfPlaneSet) ∧
      (∀ i z, TauCeti.UpperHalfPlane.hyperbolicLaplacian (fun w => u w i) z = (e : ℂ) * u z i) ∧
      ((normalized T : ℍ → EuclideanSpace ℂ (Fin 3)) =ᵐ[volume.restrict F]
        fun z => WithLp.toLp 2 (u z)) := by
  letI := action orientedGroup
  let c := ‖liftL2 B T‖⁻¹
  obtain ⟨u, hrep, hsmooth, heigen⟩ := RhoLiftRegularity.exists_smooth_scaled_lift T e c hreg
  have hu : Continuous u :=
    continuous_pi (fun i => EigenfunctionMultiplierDisk.continuous_of_coordinates (hsmooth i))
  refine ⟨u, equivariance_of_ae_scaled_lift T c u hu hrep, hsmooth, heigen, ?_⟩
  have hrepF : u =ᵐ[volume.restrict F] fun z i => (c : ℂ) * lift B T z i :=
    ae_restrict_of_ae hrep
  unfold normalized
  filter_upwards [Lp.coeFn_smul (c : ℂ) (liftL2 B T), liftL2_ae B T, hrepF] with z h₁ h₂ h₃
  have hscalar : u z = (c : ℂ) • lift B T z := h₃
  calc
    _ = (c : ℂ) • (liftL2 B T) z := h₁
    _ = (c : ℂ) • (WithLp.toLp 2 (lift B T z) : EuclideanSpace ℂ (Fin 3)) :=
      congrArg (fun w : EuclideanSpace ℂ (Fin 3) => (c : ℂ) • w) h₂
    _ = WithLp.toLp 2 (u z) := by rw [hscalar, WithLp.toLp_smul]

end Bolza.SpectralTrace.RhoLiftMode
