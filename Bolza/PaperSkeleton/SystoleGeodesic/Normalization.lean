/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartNativeMinimum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.SystoleGeodesic.Normalization

open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartUniformizingAction
open ThinPartConjugatedAction
open scoped UpperHalfPlane MatrixGroups

set_option profiler true in
set_option trace.profiler true in
set_option trace.profiler.threshold 500 in
/-- The attained period supplies its full cyclic subgroup and displacement bound
in the coordinates where the minimizing axis is vertical. -/
theorem attained_normalized_period (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)]
    (rep : ∀ g : Γ, ∃ a : SL(2, ℝ), nativeSL2 a = (g : ℍ ≃ᵢ ℍ)) :
    ∃ ell, ∃ hell : 0 < ell, ∃ p : SL(2, ℝ),
      letI : NeZero ell := ⟨ne_of_gt hell⟩
      periodGroup ell ≤ conjugated Γ (nativeSL2 p) ∧
        ∀ g : conjugated Γ (nativeSL2 p), g ≠ 1 →
          ∀ z : ℍ, ell ≤ dist z ((g : ℍ ≃ᵢ ℍ) z) := by
  obtain ⟨ell, hell, g, _, _, p, _, hp, _, hmin⟩ :=
    ThinPartNativeMinimum.attained_period Γ h rep
  letI : NeZero ell := ⟨ne_of_gt hell⟩
  have hgen := conjugated_mem Γ (nativeSL2 p) (g : ℍ ≃ᵢ ℍ) g.property
  rw [hp, periodMatrix_native] at hgen
  exact ⟨ell, hell, p, periodGroup_le_of_generator ell _ hgen,
    ThinPartNativeMinimum.conjugated_minimum Γ (nativeSL2 p) ell hmin⟩

end Bolza.PaperSkeleton.SystoleGeodesic.Normalization
