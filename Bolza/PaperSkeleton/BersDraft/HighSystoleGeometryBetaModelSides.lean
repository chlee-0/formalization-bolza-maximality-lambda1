/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaModelBanks
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaModelSides

open Set Metric
open ThinPartFermi (Plane)
open TorusTwoHoledGeomMinimum (fourHoledRegion)
open TorusTwoHoledCutModelBoundary
open HighSystoleGeometryBetaPartitionModel HighSystoleGeometryBetaPartitionLabels
open HighSystoleGeometryBetaModelBanks

theorem partition_box_subset_outer (s : Bool) :
    partitionBox s ⊆ ball (0 : Plane) 4 := by
  rw [partitionBox, closed_square_eq, open_square_zero_eq]
  rintro p ⟨hx, hy⟩
  have hc : partitionCenter s = -1 ∨ partitionCenter s = 1 := by
    cases s <;> simp [partitionCenter]
  rcases hc with hc | hc <;> rw [hc] at hx <;>
    exact ⟨⟨by linarith only [hx.1], by linarith only [hx.2]⟩,
      ⟨by linarith only [hy.1], by linarith only [hy.2]⟩⟩

private theorem inner_hole_inside (s : Bool) {i : Fin 4} (hi : insideBank s i) :
    closedBall (modelCenter i) (modelRadius i) ⊆ interior (partitionBox s) := by
  intro p hp
  rw [partition_open_eq]
  rcases hi with rfl | hi
  · change p ∈ closedBall ((0,0) : Plane) (1/2) at hp
    rw [closed_square_eq] at hp
    cases s <;> dsimp [partitionCenter] <;>
      exact ⟨⟨by linarith only [hp.1.1], by linarith only [hp.1.2]⟩,
        ⟨by linarith only [hp.2.1], by linarith only [hp.2.2]⟩⟩
  · subst i
    cases s
    · change p ∈ closedBall ((-2,0) : Plane) (1/2) at hp
      rw [closed_square_eq] at hp
      exact ⟨⟨by change -1 - 2 < p.1; linarith only [hp.1.1],
          by change p.1 < -1 + 2; linarith only [hp.1.2]⟩,
        ⟨by linarith only [hp.2.1], by linarith only [hp.2.2]⟩⟩
    · change p ∈ closedBall ((2,0) : Plane) (1/2) at hp
      rw [closed_square_eq] at hp
      exact ⟨⟨by change 1 - 2 < p.1; linarith only [hp.1.1],
          by change p.1 < 1 + 2; linarith only [hp.1.2]⟩,
        ⟨by linarith only [hp.2.1], by linarith only [hp.2.2]⟩⟩

private theorem inner_hole_outside (s : Bool) {i : Fin 4} (h₀ : i ≠ 0) (hi : ¬ insideBank s i) :
    closedBall (modelCenter i) (modelRadius i) ⊆ (partitionBox s)ᶜ := by
  intro p hp hq
  rw [partitionBox, closed_square_eq] at hq
  fin_cases i
  · exact h₀ rfl
  · cases s
    · exact hi (Or.inr rfl)
    · change p ∈ closedBall ((-2, 0) : Plane) (1/2) at hp
      rw [closed_square_eq] at hp
      have hleft : 1 - 2 ≤ p.1 := hq.1.1
      linarith only [hp.1.2, hleft]
  · exact hi (Or.inl rfl)
  · cases s
    · change p ∈ closedBall ((2, 0) : Plane) (1/2) at hp
      rw [closed_square_eq] at hp
      have hright : p.1 ≤ -1 + 2 := hq.1.2
      linarith only [hp.1.1, hright]
    · exact hi (Or.inr rfl)

/-- The entire partition rim lies in the open model four-holed sphere. -/
theorem partition_rim_interior (s : Bool) :
    frontier (partitionBox s) ⊆ interior fourHoledRegion := by
  intro p hp
  have hclosed : IsClosed (partitionBox s) := isClosed_closedBall
  rw [hclosed.frontier_eq] at hp
  rw [interior_eq_modelGerms]
  apply mem_iInter.mpr
  intro i
  by_cases h₀ : i = 0
  · subst i
    exact partition_box_subset_outer s hp.1
  · rw [modelGerm, if_neg h₀]
    intro hbad
    by_cases h : insideBank s i
    · exact hp.2 (inner_hole_inside s h hbad)
    · exact inner_hole_outside s h₀ h hbad hp.1

/-- A bank enclosed by the partition adheres to its inside. -/
theorem bank_in_inside_closure (s : Bool) (i : Fin 4) (hi : insideBank s i) :
    sphere (modelCenter i) (modelRadius i) ⊆ closure (inside s) := by
  intro p hp
  have h := model_bank_closure_of_open (i := i) isOpen_interior hp
    (inner_hole_inside s hi (sphere_subset_closedBall hp))
  rw [inter_comm] at h
  exact h

/-- A bank beyond the partition adheres to its outside. -/
theorem bank_in_outside_closure (s : Bool) (i : Fin 4) (hi : ¬ insideBank s i) :
    sphere (modelCenter i) (modelRadius i) ⊆ closure (outside s) := by
  intro p hp
  have hn : p ∈ (partitionBox s)ᶜ := by
    by_cases h₀ : i = 0
    · subst i
      exact fun h => (mem_ball.mp (partition_box_subset_outer s h)).ne (mem_sphere.mp hp)
    · exact inner_hole_outside s h₀ hi (sphere_subset_closedBall hp)
  have h := model_bank_closure_of_open (i := i) isClosed_closedBall.isOpen_compl hp hn
  rw [inter_comm] at h
  exact h

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaModelSides
