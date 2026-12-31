/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionEndpoint
import Bolza.PaperSkeleton.IntegratedChart.AC0070ChartSourceData
import Bolza.PaperSkeleton.IntegratedChart.AC0070MarkedChartSource

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070PhysicalDistortionCriterion

open MeasureTheory Model Reference Theta KYGlobal
open KYGlobal.MarkedWitness (witness)
open KYFiniteReplay.Order22PhysicalComparison (tests)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open ThetaChart.MarkingReplacement (Fibres)
open ThetaChart.ProjectiveDeckCovariance (coeff)
open LengthMap (moved)
open WPNativeQuadraticPullback (upperExpression)
open WPNativeBeltramiDifferential (realDet)
open ThinPartNativeDirichlet (cell)
open ThinPartUniformizingAction (nativeSL2)
open AC0070ChartDomain (fundamental_image_cell image_cell)
open AC0070ChartSourceData (source_data)
open AC0070MarkedChartSource (exists_source_motion)
open AC0070ThetaDistortionSewing (composition_fibres)
open AC0070ThetaDistortionEndpoint (exists_physical_distortion_lift_of_upstream)
open scoped UpperHalfPlane Topology

set_option maxHeartbeats 2000000 in
/-- Move the native distortion estimate to the actual marked Bolza
cover and its centered Dirichlet cell. -/
theorem distortionCriterion :
    ∀ p : Point, ShortestMatching.Admissible p → ShortestMatching.distortionTest tests p < 0 →
    ∃ (o : ℍ) (U : ℍ ≃ₜ ℍ) (k : ℝ),
      Fibres (surface witness) (closedDoubleFamily p.lengths (twist p)).val U ∧
      (∀ z : ℍ, ∃ C, ∃ s ∈ 𝓝 (z : ℂ), LipschitzOnWith C (upperExpression U) s) ∧
      (∀ᵐ z : ℂ, 0 < z.im → 0 < realDet (fderiv ℝ (upperExpression U) z)) ∧
      0 < k ∧ k < 1 ∧ (∀ᵐ z : ℂ, ‖coeff U z‖ ≤ k) ∧
      (∫ z in cell witness.geometry.group o, CalibrationSum.distortion (coeff U) z) < 0.09 := by
  intro p _ ht
  obtain ⟨a, e, _, he⟩ := exists_source_motion
  obtain ⟨S, R, T, L, _, _, κ, hT, hR, _, _, _, _, hκ₀, hκ₁, hLip, hReg, hEnergy⟩ :=
    exists_physical_distortion_lift_of_upstream p ht
  let o : ℍ := UpperHalfPlane.I
  have hDomain := fundamental_image_cell (nativeSL2 a) e he o
  rw [image_cell (nativeSL2 a) e he o] at hDomain
  have hE := hEnergy _ hDomain
  have hFib := composition_fibres S R hT hR
  obtain ⟨hU, hLocal, hPos, hBound, hE'⟩ := source_data a e he o hFib hLip hκ₀ hReg hE
  exact ⟨o, moved a 1 (T.trans L), κ, hU, hLocal, hPos, hκ₀, hκ₁, hBound, hE'⟩

#print axioms distortionCriterion

end Bolza.PaperSkeleton.IntegratedChart.AC0070PhysicalDistortionCriterion
