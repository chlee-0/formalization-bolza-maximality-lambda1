/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SigmaCapClassesRadial
import Bolza.SpectralTrace.SigmaCapClassesPeriodization
import Bolza.SpectralTrace.OrientedTriangleDomainAction
import Bolza.SpectralTrace.OrientedTriangleDomainPolygon
import Bolza.SpectralTrace.AbelHalfTestConvolutionTrace

/-! Reassemble the finite periodization of the self-convolution on the doubled chamber. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaCapClassesReassembly

open MeasureTheory
open scoped UpperHalfPlane BigOperators
open BolzaTriangleGeometry (orientedFundamentalPolygon)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open OrientedTriangleDomainAction OrientedTriangleDomainPolygon
open SigmaCapClassesProfile SigmaCapClassesRadial
open SigmaCapClassesPeriodization (reassemble)
open ThinPartAmbientCharts (action)
open TheoryFirst.CompactConvolution
open TwistedKernel (kernel summand)

local notation "F" => orientedFundamentalPolygon
local instance orientedAction : MulAction orientedGroup ℍ := action orientedGroup
local instance orientedIsometric : IsIsometricSMul orientedGroup ℍ := oriented_isometricSMul
local instance orientedProper : ProperlyDiscontinuousSMul orientedGroup ℍ :=
  oriented_properlyDiscontinuous

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem diagonal_at (χ : orientedGroup →* Matrix.unitaryGroup ι ℂ) {z : ℍ} (hz : z ∈ F) :
    (((∫ u in F, ∑ i, ∑ j, ‖kernel χ halfProfile z u i j‖ ^ 2) : ℝ) : ℂ) =
      Matrix.trace (kernel χ k₂ z z) := by
  classical
  obtain ⟨B, hB⟩ := oriented_bounded UpperHalfPlane.I
  obtain ⟨s, hs⟩ := AbelDistanceSupport.distanceProfile_finite_window (Γ := orientedGroup)
    F UpperHalfPlane.I B hB radius_pos.le
    (fun _ ht => AbelTriangularHalfTest.triangular_eq_zero (c := halfHeight) ht)
  obtain ⟨q, hq⟩ := finite_convolution_window (Γ := orientedGroup)
    volume halfProfile (fun _ h => halfProfile_cut h) F UpperHalfPlane.I B hB
  let t := q ∪ (s.product s).image (fun p => p.1 * p.2)
  calc
    _ = ∫ u in F, Matrix.trace (kernel χ halfProfile z u * kernel χ halfProfile u z) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (Filter.Eventually.of_forall fun u =>
        (AbelHalfTestConvolutionTrace.trace_kernel_mul_flip χ radius_pos.le z u).symm)
    _ = ∑ η ∈ t, convolution volume halfProfile z (η • z) * Matrix.trace (χ η).val :=
      reassemble χ z z s t (fun u hu => hs z hz u hu) (fun u hu => hs u hu z hz)
        (fun γ hγ δ hδ => Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(γ, δ), Finset.mem_product.mpr ⟨hγ, hδ⟩, rfl⟩))
    _ = _ := by
      rw [AiUnfold.trace_on_window χ k₂ (s := t) (z := z) (fun η h =>
        Finset.mem_union_left _ (hq z hz z hz η (by rwa [convolution_radial])))]
      simp only [convolution_radial]

/-- The DL6 squared-entry cap is the trace of the periodized radial self-convolution. -/
theorem cap_eq_diagonal (χ : orientedGroup →* Matrix.unitaryGroup ι ℂ) :
    letI := action orientedGroup
    (((∫ z in F, ∫ w in F, ∑ i, ∑ j, ‖kernel χ halfProfile z w i j‖ ^ 2) : ℝ) : ℂ) =
      ∫ z in F, Matrix.trace (kernel χ k₂ z z) := by
  rw [← integral_complex_ofReal]
  exact setIntegral_congr_fun oriented_measurableSet (fun z hz => diagonal_at χ hz)

end Bolza.SpectralTrace.SigmaCapClassesReassembly
