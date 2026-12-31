/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthTile
import Bolza.PaperSkeleton.Straightening.Simplicity
import Bolza.SpectralTrace.NativeFundamentalDomain

/-! Transport the Dirichlet cell and the distortion integral along the
orientation-preserving source motion of the KY chart. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ChartDomain

open Model MeasureTheory Set ThinPartUniformizingAction
open ThinPartNativeDirichlet (cell)
open Straightening.Simplicity (projection_eq_iff_deck)
open LengthMap (moved moved_chart motion_measurePreserving)
open WPNativeQuadraticPullback (upperExpression)
open ThetaChart.ProjectiveDeckCovariance (coeff)
open scoped UpperHalfPlane MatrixGroups

private theorem mem_cell_iff {X : Surface} {z x : ℍ} :
    z ∈ cell X.group x ↔
      ∀ q, X.projection x = X.projection q → dist z x ≤ dist z q := by
  constructor
  · intro hz q hq
    obtain ⟨g, rfl⟩ := (projection_eq_iff_deck X x q).mp hq
    exact hz g
  · intro hz g
    exact hz _ ((projection_eq_iff_deck X x _).mpr ⟨g, rfl⟩)

/-- A source isometry that identifies projection fibres carries the closed
Dirichlet cell to the closed cell at the image of its center. -/
theorem image_cell {X Y : Surface} (j : ℍ ≃ᵢ ℍ) (e : X.carrier ≃ₜ Y.carrier)
    (h : ∀ z, Y.projection (j z) = e (X.projection z)) (x : ℍ) :
    j '' cell X.group x = cell Y.group (j x) := by
  ext w
  obtain ⟨z, rfl⟩ := j.surjective w
  constructor
  · rintro ⟨v, hv, hvz⟩
    have hz : z ∈ cell X.group x := j.injective hvz ▸ hv
    refine mem_cell_iff.mpr fun q hq => ?_
    obtain ⟨u, rfl⟩ := j.surjective q
    rw [h, h] at hq
    rw [j.dist_eq, j.dist_eq]
    exact mem_cell_iff.mp hz u (e.injective hq)
  · intro hz
    refine ⟨z, mem_cell_iff.mpr fun u hu => ?_, rfl⟩
    have hq : Y.projection (j x) = Y.projection (j u) := by rw [h, h, hu]
    simpa only [j.dist_eq] using mem_cell_iff.mp hz (j u) hq

/-- The transported cell is a fundamental domain for the target surface's
actual deck group. -/
theorem fundamental_image_cell {X Y : Surface} (j : ℍ ≃ᵢ ℍ)
    (e : X.carrier ≃ₜ Y.carrier) (h : ∀ z, Y.projection (j z) = e (X.projection z))
    (x : ℍ) :
    letI := ThinPartAmbientCharts.action Y.group
    IsFundamentalDomain Y.group (j '' cell X.group x) (volume : Measure ℍ) := by
  letI := ThinPartAmbientCharts.action Y.group
  rw [image_cell j e h x]
  exact SpectralTrace.NativeFundamentalDomain.isFundamentalDomain Y.group Y.disjoint
    (ThinPartIsometryAnalytic.groups_analytic Y.group) (j x)

/-- Motion invariance of the distortion integral requires differentiability
almost everywhere on the region of integration. -/
theorem integral_distortion_moved (a b : SL(2, ℝ)) (U : ℍ ≃ₜ ℍ) {A : Set ℍ}
    (hA : MeasurableSet A)
    (hU : ∀ᵐ z : ℍ ∂(volume : Measure ℍ).restrict A,
      DifferentiableAt ℝ (upperExpression U) (z : ℂ)) :
    (∫ z : ℍ in nativeSL2 a ⁻¹' A, CalibrationSum.distortion (coeff (moved a b U)) z) =
      ∫ z : ℍ in A, CalibrationSum.distortion (coeff U) z := by
  have hm : MeasurePreserving (nativeSL2 a)
      ((volume : Measure ℍ).restrict (nativeSL2 a ⁻¹' A)) (volume.restrict A) :=
    (motion_measurePreserving a).restrict_preimage hA
  rw [← hm.integral_comp (nativeSL2 a).toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [hm.quasiMeasurePreserving.ae hU] with z hz
  change CalibrationSum.distortion (coeff (moved a b U)) z =
    CalibrationSum.distortion (coeff U) (nativeSL2 a z)
  rw [CalibrationSum.distortion, CalibrationSum.distortion, (moved_chart a b U z hz).2.2]

end Bolza.PaperSkeleton.IntegratedChart.AC0070ChartDomain

#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070ChartDomain.image_cell
#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070ChartDomain.fundamental_image_cell
#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070ChartDomain.integral_distortion_moved
