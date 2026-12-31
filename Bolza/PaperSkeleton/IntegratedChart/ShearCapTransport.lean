/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionDeckDistortion
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionProjectionNull
import Bolza.PaperSkeleton.IntegratedChart.ShearCap

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.ShearCapTransport

open MeasureTheory Model
open PaperSkeleton.Straightening.Simplicity (projection_eq_iff_deck)
open ThetaChart.MarkingReplacement (Fibres)
open ThetaChart.ProjectiveDeckCovariance (coeff)
open WPNativeBeltramiDifferential (realDet)
open WPNativeQuadraticPullback (upperExpression)
open AC0070ThetaDistortionDeckDistortion (deck_chart)
open AC0070ThetaDistortionProjectionNull (ae_pull_projection)
open scoped UpperHalfPlane

/-- Transport the three differential conditions from one native lift
over almost every intermediate point to the whole source cover. -/
theorem ae_regular_of_representatives {M N Y : Surface}
    (S : M.carrier ≃ₜ N.carrier) (T : ℍ ≃ₜ ℍ) (U : ℍ ≃ₜ ℍ)
    (hT : ∀ z, N.projection (T z) = S (M.projection z))
    (hS : MeasurePreserving S (PaperSkeleton.Model.volume M) (PaperSkeleton.Model.volume N))
    (hFib : Fibres M Y U) {k : ℝ}
    (h : ∀ᵐ x ∂PaperSkeleton.Model.volume N, ∃ z, N.projection (T z) = x ∧
      DifferentiableAt ℝ (upperExpression U) (z : ℂ) ∧
      0 < realDet (fderiv ℝ (upperExpression U) (z : ℂ)) ∧ ‖coeff U (z : ℂ)‖ ≤ k) :
    ∀ᵐ z : ℍ ∂(volume : Measure ℍ),
      DifferentiableAt ℝ (upperExpression U) (z : ℂ) ∧
      0 < realDet (fderiv ℝ (upperExpression U) (z : ℂ)) ∧ ‖coeff U (z : ℂ)‖ ≤ k := by
  filter_upwards [ae_pull_projection M (hS.quasiMeasurePreserving.ae h)] with z hz
  obtain ⟨v, hv, hDiff, hPos, hBound⟩ := hz
  have hProj : M.projection v = M.projection z := S.injective ((hT v).symm.trans hv)
  obtain ⟨g, rfl⟩ := (projection_eq_iff_deck M v z).mp hProj
  obtain ⟨hd, hp, hn⟩ := deck_chart U hFib g v hDiff
  exact ⟨hd, hp hPos, hn.trans_le hBound⟩

#print axioms ae_regular_of_representatives

end Bolza.PaperSkeleton.IntegratedChart.ShearCapTransport
