/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ThetaChart.QCNativeCoefficient
import Bolza.WPNativeHarmonicDescent

/-! The S42 coordinate equivalence uses the same cover coefficient and WP
norm as the native markings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.IntegratedChart.NativeCoordinates

open WPNativeBolzaEvaluation WPNativeReflectedBanach
open WPNativeReflectedDeckAction (lowerTopology mirrorLower)
open scoped UpperHalfPlane

attribute [local instance] lowerTopology reflectedComplete

/-- The native field-to-reflected-space equivalence with the WP norm. -/
def equiv (G : Geometry) (hS : S_B) :
    letI := normedGroup hS G
    letI := normedSpace hS G
    WPNativeBeltramiComplex.fields G.rho ≃L[ℂ] reflectedSpace G.group :=
  WPNativeHarmonicDescent.equiv MeasurableFrame.canonicalCover G.rho
    G.compatible G.positive G.measurable G.metric G.assembled G.group G.disjoint
    G.analytic G.projection G.quotient G.projection_eq G.localDiffeo G.pullback
    systole systole_pos (c1_systole_lower hS G) G.signBase G.signPositive

/-- The reflected field has the literal cover coefficient used by MRMT. -/
theorem coverCoefficient_eq (G : Geometry) (hS : S_B)
    (F : WPNativeBeltramiComplex.fields G.rho) (z : ℍ) :
    ThetaChart.QCNativeCoefficient.coverCoefficient G hS F z =
      -2 * (equiv G hS F).val (mirrorLower z) := by
  letI := normedGroup hS G
  letI := normedSpace hS G
  exact WPNativeReflectedCoverCoefficient.coefficient_apply _ _ _

/-- The inclusion bound is measured in the native WP norm. -/
theorem equiv_bound (G : Geometry) (hS : S_B) (F : WPNativeBeltramiComplex.fields G.rho) :
    letI := normedGroup hS G
    2 * ‖equiv G hS F‖ ≤ LocalMaximalityWPNorm.evaluationConstant systole * ‖F‖ := by
  letI := normedGroup hS G
  letI := normedSpace hS G
  have h := WPNativeReflectedBanach.inclusion_bound MeasurableFrame.canonicalCover G.rho
    G.compatible G.positive G.measurable G.metric G.assembled G.group G.disjoint
    G.analytic G.projection G.quotient G.projection_eq G.localDiffeo G.pullback
    systole systole_pos (c1_systole_lower hS G) G.signBase G.signPositive F
  calc
    2 * ‖equiv G hS F‖ ≤ 2 * (1 / 2 * LocalMaximalityWPNorm.evaluationConstant systole * ‖F‖) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring

end Bolza.PaperSkeleton.IntegratedChart.NativeCoordinates

#print axioms Bolza.PaperSkeleton.IntegratedChart.NativeCoordinates.equiv
#print axioms Bolza.PaperSkeleton.IntegratedChart.NativeCoordinates.coverCoefficient_eq
#print axioms Bolza.PaperSkeleton.IntegratedChart.NativeCoordinates.equiv_bound
