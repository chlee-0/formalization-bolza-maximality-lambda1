/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAmbientLengthMetric

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.SystoleGeodesic.ConjugatedMetric

open ThinPartAmbientCharts ThinPartUniformizingAction
open ThinPartConjugatedAction ThinPartConjugatedGeometry ThinPartAmbientLengthMetric
open scoped UpperHalfPlane MatrixGroups

set_option profiler true in
set_option trace.profiler true in
set_option trace.profiler.threshold 500 in
/-- Normalizing the axis preserves the physical distance on the quotient. -/
theorem conjugated_quotient_isometry (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (p : SL(2, ℝ))
    (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    letI := emetric Γ h ha
    letI := emetric (conjugated Γ (nativeSL2 p))
      (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha)
    Isometry (quotientHomeomorph Γ (nativeSL2 p)) := by
  intro x y
  exact forward_distance Γ p h ha x y

end Bolza.PaperSkeleton.SystoleGeodesic.ConjugatedMetric
