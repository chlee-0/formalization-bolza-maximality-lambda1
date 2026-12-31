/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThetaFamily.Symmetry.ClosedDoubleFamily
import Bolza.PaperSkeleton.KYGlobal.NativeLiftReadout

/-! The lift-to-marking join for the actual closed theta double.

The integrated chart uses the native calibration
and the Schwarzian image argument.
-/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070MarkedChartCore

open Model Reference HarmonicModel MeasureTheory Theta KYGlobal
open KYGlobal.MarkedWitness (witness)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open ThetaChart.MarkingReplacement (Fibres)
open ThetaChart.NativeMarkedReadout (CoverMarking)
open ThetaChart.ProjectiveDeckCovariance (coeff)
open ThinPartNativeDirichlet (cell)
open WPNativeBeltramiDifferential (realDet)
open WPNativeQuadraticPullback (upperExpression)
open CalibrationSum (distortion)
open scoped Topology UpperHalfPlane

local notation "Field" => WPNativeBeltramiComplex.fields witness.geometry.rho

/-- The physical distortion proof supplies one lift to the closed double.
The fiber, regularity, coefficient, and energy conditions all concern that lift. -/
def DistortionCriterion (tests : ShortestMatching.TestFunctions) : Prop :=
  ∀ p : Point, ShortestMatching.Admissible p → ShortestMatching.distortionTest tests p < 0 →
    ∃ (o : ℍ) (U : ℍ ≃ₜ ℍ) (k : ℝ),
      Fibres (surface witness) (closedDoubleFamily p.lengths (twist p)).val U ∧
      (∀ z : ℍ, ∃ C, ∃ s ∈ 𝓝 (z : ℂ), LipschitzOnWith C (upperExpression U) s) ∧
      (∀ᵐ z : ℂ, 0 < z.im → 0 < realDet (fderiv ℝ (upperExpression U) z)) ∧
      0 < k ∧ k < 1 ∧ (∀ᵐ z : ℂ, ‖coeff U z‖ ≤ k) ∧
      (∫ z in cell witness.geometry.group o, distortion (coeff U) z) < 0.09

/-- The native chart produces a marking on the lift's target and retains
the energy bound on the same Dirichlet cell. `NativeLiftChart` uses
`NativeCoordinates.coverCoefficient_eq` and `NativeCellNorm.norm_sq_eq_cell_integral`.
`NativeLiftReadout.exists_native_marking` supplies the realized members and
the identity marking at zero. -/
theorem exists_coverMarking_of_lift (o : ℍ) {Y : GenusTwo} {U : ℍ ≃ₜ ℍ}
    (hU : Fibres (surface witness) Y.val U)
    (hLip : ∀ z : ℍ, ∃ C, ∃ s ∈ 𝓝 (z : ℂ), LipschitzOnWith C (upperExpression U) s)
    (hp : ∀ᵐ z : ℂ, 0 < z.im → 0 < realDet (fderiv ℝ (upperExpression U) z))
    {k : ℝ} (hk0 : 0 < k) (hk : k < 1) (hb : ∀ᵐ z : ℂ, ‖coeff U z‖ ≤ k)
    (hE : (∫ z in cell witness.geometry.group o, distortion (coeff U) z) < 0.09) :
    ∃ (F : Field) (W : ℍ ≃ₜ ℍ), wpNorm witness F < 0.30 ∧
      wpNorm witness F ^ 2 ≤ (∫ z in cell witness.geometry.group o, distortion (coeff U) z) ∧
      CoverMarking witness F Y W :=
  NativeLiftChart.exists_coverMarking witness o
    (fun _ hF => NativeLiftReadout.exists_native_marking
      (hF.le.trans (by norm_num : (0.30 : ℝ) ≤ 3 / 10))) hU hLip hp hk0 hk hb hE

/-- Apply the native chart reduction to the marking of the same theta double
used by the fitted tests. -/
theorem chartReduction_of_upstream {T : ThetaFamily} {tests : ShortestMatching.TestFunctions}
    (hT : T.surface = closedDoubleFamily) (criterion : DistortionCriterion tests) :
    ShortestMatching.ChartReduction witness NativeTops.chart T tests := by
  apply NativeTops.chartReduction_of_markings
  intro p hp ht
  obtain ⟨o, U, k, hU, hLip, hPos, hk0, hk, hb, hE⟩ := criterion p hp ht
  have hTarget : atPoint T p = closedDoubleFamily p.lengths (twist p) := by
    rw [atPoint, hT]
  have hFibres : Fibres (surface witness) (atPoint T p).val U := by rwa [hTarget]
  obtain ⟨F, W, hF, _, hW⟩ := exists_coverMarking_of_lift o hFibres hLip hPos hk0 hk hb hE
  refine ⟨F, atPoint T p, W, ?_, hF.trans_le (by norm_num), hW⟩
  exact ⟨@IsometryEquiv.refl _ (intrinsicMetric (atPoint T p).val).toPseudoEMetricSpace⟩

end Bolza.PaperSkeleton.IntegratedChart.AC0070MarkedChartCore

#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070MarkedChartCore.DistortionCriterion
#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070MarkedChartCore.exists_coverMarking_of_lift
#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070MarkedChartCore.chartReduction_of_upstream