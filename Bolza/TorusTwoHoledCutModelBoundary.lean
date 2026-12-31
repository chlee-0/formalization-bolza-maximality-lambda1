/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledGeomMinimum
public import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutModelBoundary

open Set Metric
open ThinPartFermi (Plane)
open TorusTwoHoledGeomMinimum (fourHoledRegion)

/-- The outer circle followed by the left, middle and right inner circles. -/
def modelCenter : Fin 4 → Plane := ![0, (-2, 0), 0, (2, 0)]

def modelRadius : Fin 4 → ℝ := ![4, 1 / 2, 1 / 2, 1 / 2]

def modelBank (i : Fin 4) : Set fourHoledRegion :=
  (Subtype.val : fourHoledRegion → Plane) ⁻¹' sphere (modelCenter i) (modelRadius i)

theorem interior_iff (p : Plane) :
    p ∈ interior fourHoledRegion ↔ ‖p‖ < 4 ∧ (1 / 2 : ℝ) < ‖p - (-2, 0)‖ ∧
      (1 / 2 : ℝ) < ‖p‖ ∧ (1 / 2 : ℝ) < ‖p - (2, 0)‖ := by
  have h : fourHoledRegion =
      closedBall (0 : Plane) 4 ∩
        ((ball ((-2, 0) : Plane) (1 / 2))ᶜ ∩
          ((ball (0 : Plane) (1 / 2))ᶜ ∩ (ball ((2, 0) : Plane) (1 / 2))ᶜ)) := by
    ext q
    simp only [fourHoledRegion, mem_setOf_eq, mem_inter_iff, mem_closedBall, mem_compl_iff,
      mem_ball, dist_eq_norm, sub_zero, not_lt]
  rw [h, interior_inter, interior_inter, interior_inter, interior_compl, interior_compl,
    interior_compl, interior_closedBall _ (by norm_num : (4 : ℝ) ≠ 0),
    closure_ball _ (by norm_num : (1 / 2 : ℝ) ≠ 0),
    closure_ball _ (by norm_num : (1 / 2 : ℝ) ≠ 0),
    closure_ball _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  simp only [mem_inter_iff, mem_compl_iff, mem_closedBall, mem_ball, dist_eq_norm, sub_zero, not_le]

theorem not_mem_interior_iff_mem_bank (p : fourHoledRegion) :
    p.val ∉ interior fourHoledRegion ↔ ∃ i : Fin 4, p ∈ modelBank i := by
  have hp : ‖p.val‖ ≤ 4 ∧ (1 / 2 : ℝ) ≤ ‖p.val - (-2, 0)‖ ∧
      (1 / 2 : ℝ) ≤ ‖p.val‖ ∧ (1 / 2 : ℝ) ≤ ‖p.val - (2, 0)‖ := p.property
  rw [interior_iff]
  constructor
  · intro h
    by_cases h₀ : ‖p.val‖ < 4
    · by_cases h₁ : (1 / 2 : ℝ) < ‖p.val - (-2, 0)‖
      · by_cases h₂ : (1 / 2 : ℝ) < ‖p.val‖
        · have h₃ : ¬ (1 / 2 : ℝ) < ‖p.val - (2, 0)‖ := fun h₃ => h ⟨h₀, h₁, h₂, h₃⟩
          exact ⟨3, by simpa [modelBank, modelCenter, modelRadius, mem_sphere, dist_eq_norm]
            using le_antisymm (le_of_not_gt h₃) hp.2.2.2⟩
        · exact ⟨2, by simpa [modelBank, modelCenter, modelRadius, mem_sphere, dist_eq_norm]
            using le_antisymm (le_of_not_gt h₂) hp.2.2.1⟩
      · exact ⟨1, by simpa [modelBank, modelCenter, modelRadius, mem_sphere, dist_eq_norm]
          using le_antisymm (le_of_not_gt h₁) hp.2.1⟩
    · exact ⟨0, by simpa [modelBank, modelCenter, modelRadius, mem_sphere, dist_eq_norm]
        using le_antisymm hp.1 (le_of_not_gt h₀)⟩
  · rintro ⟨i, hi⟩ ⟨h₀, h₁, h₂, h₃⟩
    fin_cases i
    · have he : ‖p.val‖ = 4 := by
        simpa [modelBank, modelCenter, modelRadius, mem_sphere, dist_eq_norm] using hi
      exact (ne_of_lt h₀) he
    · have he : ‖p.val - (-2, 0)‖ = (1 / 2 : ℝ) := by
        simpa [modelBank, modelCenter, modelRadius, mem_sphere, dist_eq_norm] using hi
      exact (ne_of_gt h₁) he
    · have he : ‖p.val‖ = (1 / 2 : ℝ) := by
        simpa [modelBank, modelCenter, modelRadius, mem_sphere, dist_eq_norm] using hi
      exact (ne_of_gt h₂) he
    · have he : ‖p.val - (2, 0)‖ = (1 / 2 : ℝ) := by
        simpa [modelBank, modelCenter, modelRadius, mem_sphere, dist_eq_norm] using hi
      exact (ne_of_gt h₃) he

end Bolza.TorusTwoHoledCutModelBoundary
