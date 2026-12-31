/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LiftChart
import Bolza.PaperSkeleton.IntegratedChart.NativeCellNorm
import Bolza.PaperSkeleton.IntegratedChart.NativeCoordinates
import Bolza.PaperSkeleton.IntegratedChart.NativeFieldDimension
import Bolza.PaperSkeleton.HarmonicModel
import Bolza.SpectralTrace.NativeSurfaceCellArea

/-! The energy-to-marking theorem on the native Dirichlet cell, with the
WP norm and the same cover coefficient as the realized harmonic fields. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.IntegratedChart.NativeLiftChart

open MeasureTheory Model Reference HarmonicModel WPNativeBolzaEvaluation
open ThinPartAmbientCharts (action)
open ThinPartNativeDirichlet (cell)
open ThetaChart.MarkingReplacement (Fibres)
open ThetaChart.NativeMarkedReadout (CoverMarking)
open ThetaChart.ProjectiveDeckCovariance (coeff)
open WPNativeBeltramiDifferential (realDet)
open WPNativeQuadraticPullback (upperExpression)
open WPNativeReflectedDeckAction (lowerTopology)
open WPNativeReflectedBanach (reflectedComplete)
open scoped UpperHalfPlane Topology

attribute [local instance] lowerTopology reflectedComplete

/-- The closed native cell meets the hypotheses of the calibration sum. -/
theorem domain (B : BolzaWitness) (o : ℍ) :
    letI := action B.geometry.group
    CalibrationJoin.Domain B.geometry.group (cell B.geometry.group o) := by
  letI := action B.geometry.group
  obtain ⟨_, hFundamental, hBounded⟩ := SpectralTrace.NativeFundamentalDomain.bolza B.geometry o
  exact CalibrationJoin.domain_of_cell (fun _ _ => rfl) (surface B).orientation
    (SpectralTrace.NativeFundamentalDomain.bolza_countable B.geometry)
    (Q1BDeckActionInstances.Proper.properlyDiscontinuousSMul B.geometry)
    hFundamental hBounded
    (ThinPartNativeDirichlet.translates_cover B.geometry.group B.geometry.disjoint o)
    (SpectralTrace.NativeSurfaceCellArea.cell_area B.geometry o)

/-- The cell energy produces a cover marking in the native WP ball.
The small-field markings are supplied. -/
theorem exists_coverMarking (B : BolzaWitness) (o : ℍ)
    (marking : ∀ v : WPNativeBeltramiComplex.fields B.geometry.rho, wpNorm B v < 0.30 →
      ∃ (X : GenusTwo) (W : ℍ ≃ₜ ℍ), CoverMarking B v X W)
    {Y : GenusTwo} {U : ℍ ≃ₜ ℍ} (hU : Fibres (surface B) Y.val U)
    (hLip : ∀ z : ℍ, ∃ C, ∃ s ∈ 𝓝 (z : ℂ), LipschitzOnWith C (upperExpression U) s)
    (hp : ∀ᵐ z : ℂ, 0 < z.im → 0 < realDet (fderiv ℝ (upperExpression U) z))
    {k : ℝ} (hk0 : 0 < k) (hk : k < 1) (hb : ∀ᵐ z : ℂ, ‖coeff U z‖ ≤ k)
    (hE : ∫ z in cell B.geometry.group o, CalibrationSum.distortion (coeff U) z < 0.09) :
    ∃ (v : WPNativeBeltramiComplex.fields B.geometry.rho) (W : ℍ ≃ₜ ℍ),
      wpNorm B v < 0.30 ∧
      wpNorm B v ^ 2 ≤ ∫ z in cell B.geometry.group o, CalibrationSum.distortion (coeff U) z ∧
      CoverMarking B v Y W := by
  letI := action B.geometry.group
  letI := normedGroup B.systoleInput B.geometry
  letI := normedSpace B.systoleInput B.geometry
  have hDim : Module.finrank ℂ (WPNativeBeltramiComplex.fields B.geometry.rho) = 3 :=
    NativeFieldDimension.wp_finrank_three B.geometry B.systoleInput
  let J := NativeCoordinates.equiv B.geometry B.systoleInput
  have hCover := NativeCoordinates.coverCoefficient_eq B.geometry B.systoleInput
  have hNorm (v : WPNativeBeltramiComplex.fields B.geometry.rho) :
      ‖v‖ ^ 2 = ∫ z : ℍ in cell B.geometry.group o, ‖ThetaChart.SmallSchwarzian.coef (J v).val z‖ ^ 2 :=
    (NativeCellNorm.norm_sq_eq_cell_integral B.geometry B.systoleInput o v).trans
      (integral_congr_ae (.of_forall fun z => by
        change ‖ThetaChart.QCNativeCoefficient.coverCoefficient B.geometry B.systoleInput v z‖ ^ 2 =
          ‖ThetaChart.SmallSchwarzian.coef (J v).val z‖ ^ 2
        rw [hCover, ThetaChart.SmallSchwarzian.coef_upper]))
  exact LiftChart.exists_coverMarking B (domain B o) hDim J evaluationConstant_sq_upper
    (NativeCoordinates.equiv_bound B.geometry B.systoleInput) hCover hNorm marking hU hLip hp hk0 hk hb hE

end Bolza.PaperSkeleton.IntegratedChart.NativeLiftChart

#print axioms Bolza.PaperSkeleton.IntegratedChart.NativeLiftChart.domain
#print axioms Bolza.PaperSkeleton.IntegratedChart.NativeLiftChart.exists_coverMarking
