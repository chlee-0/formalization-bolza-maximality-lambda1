/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonMarkedDeveloping

/-! A Belyi comparison selected with both axis endpoint values. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.NativeAxisComparison

open GluedCurve
open R2EOctagonBelyiSide.Action (pOct)
open R2EOctagonBelyiSide.Points (center midpoint)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)

/-- The developing comparison with the positive real axis selected. -/
def comparison (N : Normalization) : BiholomorphicComparison (octagonQuotient N) :=
  (OctagonMarkedDeveloping.exists_axis_comparison N).choose

theorem center_branch (N : Normalization) :
    BranchProjection.branch ((comparison N).homeomorph (pOct center)) = ((0 : ℂ) : OnePoint ℂ) :=
  (OctagonMarkedDeveloping.exists_axis_comparison N).choose_spec.1

theorem midpoint_branch (N : Normalization) :
    BranchProjection.branch ((comparison N).homeomorph (pOct midpoint)) = ((1 : ℂ) : OnePoint ℂ) :=
  (OctagonMarkedDeveloping.exists_axis_comparison N).choose_spec.2

end Bolza.KYBall.NativeAxisComparison

#print axioms Bolza.KYBall.NativeAxisComparison.center_branch
#print axioms Bolza.KYBall.NativeAxisComparison.midpoint_branch
