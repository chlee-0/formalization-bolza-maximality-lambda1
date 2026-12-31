/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.RhoModeRows
import Bolza.SpectralTrace.RhoCapBound
import Bolza.SpectralTrace.OrientedTriangleDomainAction
import Bolza.SpectralTrace.OrientedTriangleDomainPolygon

/-! Two orthonormal smooth rho modes cannot both lie below the manuscript thresholds. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.RhoModeDomain

open MeasureTheory
open scoped UpperHalfPlane Matrix
open BolzaTriangleGeometry (orientedFundamentalPolygon)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open ThinPartAmbientCharts (action)
open OrientedTriangleDomainAction OrientedTriangleDomainPolygon
open EigenfunctionMultiplierDisk (upperCoordinates)
open SigmaModeDomainBase (DomainL2)
open RhoCharacter (rhoChar)

local notation "F" => orientedFundamentalPolygon

theorem not_two_low_modes (e : Fin 2 → ℝ) (v : Fin 2 → DomainL2 F (Fin 3))
    (u : Fin 2 → ℍ → Fin 3 → ℂ) (hv : Orthonormal ℂ v)
    (h₁ : e 0 ≤ 4) (h₂ : e 1 ≤ 10) :
    letI := action orientedGroup
    (∀ j γ w, u j (γ • w) = (rhoChar γ).val *ᵥ u j w) →
    (∀ j i, ContDiffOn ℝ 2 (upperCoordinates (fun w => u j w i)) UpperHalfPlane.upperHalfPlaneSet) →
    (∀ j i w, TauCeti.UpperHalfPlane.hyperbolicLaplacian (fun a => u j a i) w = (e j : ℂ) * u j w i) →
    (∀ j, (v j : ℍ → EuclideanSpace ℂ (Fin 3)) =ᵐ[volume.restrict F]
      fun w => WithLp.toLp 2 (u j w)) → False := by
  letI := action orientedGroup
  letI := oriented_isometricSMul
  letI := oriented_properlyDiscontinuous
  letI := oriented_volume_invariant
  letI := oriented_countable
  intro hχ hu he hvu
  obtain ⟨B, hB⟩ := oriented_bounded UpperHalfPlane.I
  have h := RhoModeRows.transform_sum_le rhoChar F oriented_measurableSet UpperHalfPlane.I B hB
    oriented_isFundamentalDomain e v u hv hχ hu he hvu
  exact RhoTriangularModes.not_two_low_of_transform_sum e h₁ h₂ (h.trans_lt RhoCapBound.cap_lt)

end Bolza.SpectralTrace.RhoModeDomain
