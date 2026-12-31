/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SigmaCapClassesRadial
import Bolza.SpectralTrace.SigmaCapClassesBound
import Bolza.SpectralTrace.OrientedTriangleDomainAction
import Bolza.SpectralTrace.OrientedTriangleDomainPolygon
import Mathlib.MeasureTheory.Integral.Prod

/-! Each scalar displacement coefficient is integrable on the compact doubled chamber. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaCapClassesIntegrability

open MeasureTheory
open scoped UpperHalfPlane
open BolzaTriangleGeometry (orientedFundamentalPolygon)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open OrientedTriangleDomainAction (oriented_measurePreserving)
open OrientedTriangleDomainPolygon (oriented_isCompact)
open SigmaCapClassesProfile SigmaCapClassesRadial SigmaCapClassesBound
open ThinPartAmbientCharts (action)
open TheoryFirst.CompactConvolution (convolution)

theorem integrable_displacement (γ : orientedGroup) :
    letI := action orientedGroup
    IntegrableOn (fun z : ℍ => k₂ (dist z (γ • z))) orientedFundamentalPolygon := by
  letI := action orientedGroup
  let μ := (volume : Measure ℍ).restrict orientedFundamentalPolygon
  letI : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr oriented_isCompact.measure_ne_top
  let H := fun p : ℍ × ℍ =>
    halfProfile (dist p.1 p.2) * halfProfile (dist p.2 (γ • p.1))
  have hH : Measurable H :=
    (profile_measurable.comp (measurable_fst.dist measurable_snd)).mul
      (profile_measurable.comp (measurable_snd.dist
        ((oriented_measurePreserving γ).measurable.comp measurable_fst)))
  rw [show (fun z : ℍ => k₂ (dist z (γ • z))) = fun z => convolution volume halfProfile z (γ • z)
    from funext fun z => (convolution_radial z (γ • z)).symm]
  exact (integrable_const (μ := μ) (∫ u : ℍ, ‖halfProfile (dist u UpperHalfPlane.I)‖ ^ 2)).mono'
    hH.aestronglyMeasurable.integral_prod_right'
    (Filter.Eventually.of_forall fun z => convolution_bound z (γ • z))

end Bolza.SpectralTrace.SigmaCapClassesIntegrability
