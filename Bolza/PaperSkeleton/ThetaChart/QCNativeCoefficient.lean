/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.LocalMaxTopComponents
import Bolza.NativeMemberCoverBers
import Bolza.T3NativeWPCover
import Bolza.WPNativeReflectedCoverCoefficient

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ThetaChart.QCNativeCoefficient

open WPNativeBolzaEvaluation
open scoped UpperHalfPlane ENNReal

/-- The preferred coefficient on the upper half-plane of the given reference cover. -/
def coverCoefficient (G : Geometry) (hS : S_B)
    (F : WPNativeBeltramiComplex.fields G.rho) : ℍ → ℂ :=
  letI := normedGroup hS G
  letI := normedSpace hS G
  fun z => WPNativeReflectedCoverCoefficient.nativeCoefficient
    MeasurableFrame.canonicalCover G.rho G.compatible G.positive G.measurable
    G.metric G.assembled G.group G.disjoint G.analytic G.projection G.quotient
    G.projection_eq G.localDiffeo G.pullback systole systole_pos
    (c1_systole_lower hS G) G.signBase G.signPositive F z

theorem coverCoefficient_norm (G : Geometry) (hS : S_B)
    (F : WPNativeBeltramiComplex.fields G.rho) (z : ℍ) :
    ‖coverCoefficient G hS F z‖ =
      WPNativeBeltramiField.pointNorm F.val G.metric (G.projection z) := by
  letI := normedGroup hS G
  letI := normedSpace hS G
  have h := WPNativeReflectedCoverCoefficient.nativeCoefficient_pointnorm
    MeasurableFrame.canonicalCover G.rho G.compatible G.positive G.measurable
    G.metric G.assembled G.group G.disjoint G.analytic G.projection G.quotient
    G.projection_eq G.localDiffeo G.pullback systole systole_pos
    (c1_systole_lower hS G) G.signBase G.signPositive F z
  rw [WPNativeBeltramiField.pointNorm_eq F.val F.property.1 MeasurableFrame.canonicalCover
      G.rho G.compatible G.metric G.assembled]
  exact h

/-- A bound on the preferred coefficient controls the native field at every
point, since the same reference projection is surjective. -/
theorem pointNorm_le_of_coverCoefficient_le (G : Geometry) (hS : S_B)
    (F : WPNativeBeltramiComplex.fields G.rho) {b : ℝ}
    (h : ∀ z, ‖coverCoefficient G hS F z‖ ≤ b) (p : GluedCurve.Space) :
    WPNativeBeltramiField.pointNorm F.val G.metric p ≤ b := by
  obtain ⟨z, rfl⟩ := T3NativeWPCover.surjective G p
  rw [← coverCoefficient_norm G hS F z]
  exact h z

/-- The field of a realized member supplies the very same planar input
to the native normalized Beltrami solver. -/
theorem memberCoefficient_eq_zeroExtend (G : Geometry) (hS : S_B)
    {F : WPNativeBeltramiComplex.fields G.rho}
    (M : LocalMaxTopComponents.RealizedMember G hS F) :
    NativeMemberCoverBers.memberCoefficient G (M.t • T3Corrector.DT M.xh)
      (M.t • T3Corrector.DT M.yh) hS =
      WPNativeUpperPlanarLInfinity.zeroExtend (coverCoefficient G hS F) := by
  calc
    _ = WPNativeUpperPlanarLInfinity.zeroExtend (coverCoefficient G hS
        (T3QuadraticDictionary.field G (T3NativeWPUnits.normalizedDirection G
          (M.t • T3Corrector.DT M.xh) (M.t • T3Corrector.DT M.yh)))) := rfl
    _ = _ := congrArg (fun F' =>
      WPNativeUpperPlanarLInfinity.zeroExtend (coverCoefficient G hS F')) M.field_eq

set_option pp.fullNames true in
#print axioms coverCoefficient_norm
set_option pp.fullNames true in
#print axioms pointNorm_le_of_coverCoefficient_le

set_option pp.fullNames true in
#print axioms memberCoefficient_eq_zeroExtend

end Bolza.PaperSkeleton.ThetaChart.QCNativeCoefficient
