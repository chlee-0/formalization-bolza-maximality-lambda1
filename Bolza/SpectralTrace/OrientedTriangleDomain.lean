/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.OrientedTriangleDomainAction
import Bolza.SpectralTrace.OrientedTriangleDomainPolygon
import Bolza.SpectralTrace.SigmaModeDomain

/-! One-mode exclusion on the orientation-preserving (2,3,8) orbifold. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.OrientedTriangleDomain

open MeasureTheory
open scoped UpperHalfPlane Matrix BigOperators
open BolzaTriangleGeometry (orientedFundamentalPolygon)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open OrientedTriangleDomainAction
open OrientedTriangleDomainPolygon (oriented_bounded oriented_measurableSet)
open ThinPartAmbientCharts (action)
open EigenfunctionMultiplierDisk (upperCoordinates)
open SigmaModeDomainBase (DomainL2)
open SigmaModeRowsBase (testHeight testRadius)
open AbelDistanceSupport (distanceProfile)
open AbelTriangularHalfTest (triangular)
open TwistedKernel (kernel)

/-- The bounded fundamental polygon supplies the kernel action and L² row
identities for the one-mode comparison with the orbifold cap. -/
theorem four_lt_of_smooth_triangle_mode {ι : Type*} [Fintype ι] [DecidableEq ι]
    (χ : orientedGroup →* Matrix.unitaryGroup ι ℂ) (e : ℝ)
    (v : DomainL2 orientedFundamentalPolygon ι) (u : ℍ → ι → ℂ) (hv : ‖v‖ = 1) :
    letI := action orientedGroup
    (∀ γ w, u (γ • w) = (χ γ).val *ᵥ u w) →
    (∀ i, ContDiffOn ℝ 2 (upperCoordinates (fun w => u w i)) UpperHalfPlane.upperHalfPlaneSet) →
    (∀ i w, TauCeti.UpperHalfPlane.hyperbolicLaplacian (fun a => u a i) w = (e : ℂ) * u w i) →
    ((v : ℍ → EuclideanSpace ℂ ι) =ᵐ[volume.restrict orientedFundamentalPolygon]
      fun w => WithLp.toLp 2 (u w)) →
    ((∫ z in orientedFundamentalPolygon, ∫ w in orientedFundamentalPolygon,
      ∑ i, ∑ j, ‖kernel χ (distanceProfile (triangular testHeight testRadius)) z w i j‖ ^ 2)
        ≤ 911 / 1152) →
    4 < e := by
  letI := action orientedGroup
  letI := oriented_isometricSMul
  letI := oriented_properlyDiscontinuous
  letI := oriented_volume_invariant
  letI := oriented_countable
  obtain ⟨B, hB⟩ := oriented_bounded UpperHalfPlane.I
  exact SigmaModeDomain.four_lt_of_smooth_mode χ orientedFundamentalPolygon oriented_measurableSet
    UpperHalfPlane.I B hB oriented_isFundamentalDomain e v u hv

end Bolza.SpectralTrace.OrientedTriangleDomain
