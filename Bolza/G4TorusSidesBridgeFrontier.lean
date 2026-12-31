/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesAnnulusBank
public import Bolza.G4AnnulusRadial

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesBridgeFrontier

open Set PaperSkeleton.Model
open G4TorusSidesAnnulusBank

variable {X : Surface} {A : Set X.carrier}

theorem bridge_level_compact (E : unitInterval × UnitAddCircle ≃ₜ A) (t : unitInterval) :
    IsCompact (level E t) := by
  letI positiveCirclePeriod : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  exact isCompact_range (continuous_subtypeVal.comp (E.continuous.comp
    (continuous_const.prodMk continuous_id)))

theorem bridge_closed (E : unitInterval × UnitAddCircle ≃ₜ A) : IsClosed A := by
  letI positiveCirclePeriod : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have he : range ((Subtype.val : A → X.carrier) ∘ E) = A := by
    rw [E.surjective.range_comp, Subtype.range_val]
  rw [← he]
  exact (isCompact_range (continuous_subtypeVal.comp E.continuous)).isClosed

/-- The two full marked ends account for the whole ambient frontier. -/
theorem bridge_frontier (E : unitInterval × UnitAddCircle ≃ₜ A) :
    frontier A = level E 0 ∪ level E 1 := by
  have hA := bridge_closed E
  apply Subset.antisymm
  · intro y hy
    let z : A := ⟨y, frontier_subset_closure.trans hA.closure_eq.subset hy⟩
    rcases (G4AnnulusRadial.mem_frontier_iff_on_bank (X := X) hA E z).mp hy with h | h
    · exact Or.inl ((mem_level_iff E 0 z).mpr h)
    · exact Or.inr ((mem_level_iff E 1 z).mpr h)
  · rintro y (⟨θ, rfl⟩ | ⟨θ, rfl⟩)
    · have he := congrArg Prod.fst (E.symm_apply_apply (0, θ))
      exact (G4AnnulusRadial.mem_frontier_iff_on_bank (X := X) hA E (E (0, θ))).mpr (Or.inl he)
    · have he := congrArg Prod.fst (E.symm_apply_apply (1, θ))
      exact (G4AnnulusRadial.mem_frontier_iff_on_bank (X := X) hA E (E (1, θ))).mpr (Or.inr he)

theorem disjoint_bridge_ends (E : unitInterval × UnitAddCircle ≃ₜ A) :
    Disjoint (level E 0) (level E 1) := by
  apply disjoint_left.mpr
  rintro y ⟨θ, hθ⟩ ⟨φ, hφ⟩
  have he : E (0, θ) = E (1, φ) := Subtype.ext (hθ.trans hφ.symm)
  have hrad := congrArg Prod.fst (E.injective he)
  exact zero_ne_one hrad

end Bolza.G4TorusSidesBridgeFrontier
