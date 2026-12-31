/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Inputs

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.FirstCut

open Set TauCeti
open Domain Inputs

/-- The outer-to-outer path through the three seams and the first arc
of each inner cuff. -/
def firstCut (P : PlanarPantSeams) : Path P.x₀ P.y₀ :=
  ((((P.seam₀₁.path.trans (P.cuff₁.arc false)).trans P.seam₁₂.path).trans
    (P.cuff₂.arc false)).trans P.seam₂₀.path)

theorem firstCut_range (P : PlanarPantSeams) :
    range (firstCut P) =
      P.seamTrace ∪ (range (P.cuff₁.arc false) ∪ range (P.cuff₂.arc false)) := by
  simp only [firstCut, Path.trans_range, PlanarPantSeams.seamTrace,
    union_assoc, union_left_comm, union_comm]

private theorem cut_join_left (P : PlanarPantSeams) :
    Function.Injective ((P.seam₀₁.path.trans (P.cuff₁.arc false)).trans P.seam₁₂.path) := by
  have h₁ := P.interior_disjoint_cuff₁.mono_right (P.cuff₁.range_subset false)
  have h₀₁ : P.x₀ ∉ range (P.cuff₁.arc false) := fun h =>
    P.cuffs₀₁.notMem_of_mem_left P.cuff₀.source_mem (P.cuff₁.range_subset false h)
  have h₂₁ : P.x₂ ∉ range (P.cuff₁.arc false) := fun h =>
    P.cuffs₁₂.notMem_of_mem_right P.cuff₂.source_mem (P.cuff₁.range_subset false h)
  refine Path.injective_trans_trans P.seam₀₁.injective (P.cuff₁.injective false)
    P.seam₁₂.injective ?_ ?_ P.seams₀₁₁₂
  · exact P.seam₀₁.inter_target h₁ h₀₁ (P.cuff₁.arc false).source_mem_range
  · rw [inter_comm]
    exact P.seam₁₂.inter_source h₁ (P.cuff₁.arc false).target_mem_range h₂₁

private theorem cut_injective (P : PlanarPantSeams) : Function.Injective (firstCut P) := by
  have h₁ := P.interior_disjoint_cuff₁.mono_right (P.cuff₁.range_subset false)
  have h₂ := P.interior_disjoint_cuff₂.mono_right (P.cuff₂.range_subset false)
  have h₀₂ : P.x₀ ∉ range (P.cuff₂.arc false) := fun h =>
    P.cuffs₀₂.notMem_of_mem_left P.cuff₀.source_mem (P.cuff₂.range_subset false h)
  have h₀₂' : P.y₀ ∉ range (P.cuff₂.arc false) := fun h =>
    P.cuffs₀₂.notMem_of_mem_left P.cuff₀.target_mem (P.cuff₂.range_subset false h)
  have h₀₁ : P.y₀ ∉ range (P.cuff₁.arc false) := fun h =>
    P.cuffs₀₁.notMem_of_mem_left P.cuff₀.target_mem (P.cuff₁.range_subset false h)
  have h₁₂ : P.x₁ ∉ range (P.cuff₂.arc false) := fun h =>
    P.cuffs₁₂.notMem_of_mem_left P.cuff₁.source_mem (P.cuff₂.range_subset false h)
  have h₁₂' : P.y₁ ∉ range (P.cuff₂.arc false) := fun h =>
    P.cuffs₁₂.notMem_of_mem_left P.cuff₁.target_mem (P.cuff₂.range_subset false h)
  have h₂₁ : P.y₂ ∉ range (P.cuff₁.arc false) := fun h =>
    P.cuffs₁₂.notMem_of_mem_right P.cuff₂.target_mem (P.cuff₁.range_subset false h)
  have hc₁₂ := P.cuffs₁₂.mono (P.cuff₁.range_subset false) (P.cuff₂.range_subset false)
  change Function.Injective
    (((((P.seam₀₁.path.trans (P.cuff₁.arc false)).trans P.seam₁₂.path).trans
      (P.cuff₂.arc false)).trans P.seam₂₀.path))
  apply Path.injective_trans_trans (cut_join_left P) (P.cuff₂.injective false)
    P.seam₂₀.injective
  · simp only [Path.trans_range, union_inter_distrib_right,
      (P.seam₀₁.disjoint_range h₂ h₀₂ h₁₂).inter_eq, hc₁₂.inter_eq, empty_union]
    exact P.seam₁₂.inter_target h₂ h₁₂' (P.cuff₂.arc false).source_mem_range
  · rw [inter_comm]
    exact P.seam₂₀.inter_source h₂ (P.cuff₂.arc false).target_mem_range h₀₂'
  · simp only [Path.trans_range, disjoint_union_left]
    exact ⟨⟨P.seams₀₁₂₀, (P.seam₂₀.disjoint_range h₁ h₂₁ h₀₁).symm⟩, P.seams₁₂₂₀⟩

theorem firstCut_isCrosscut (P : PlanarPantSeams) : (firstCut P).IsCrosscut (inside P.C₀) := by
  have hi := cut_injective P
  rw [Path.isCrosscut_def, show frontier (inside P.C₀) = P.C₀ from
    P.cuff₀.isJordanCurve.frontier_filledHull_sdiff]
  refine ⟨hi, P.cuff₀.source_mem, P.cuff₀.target_mem, ?_⟩
  have hs : range (firstCut P) \ {P.x₀, P.y₀} ⊆ inside P.C₀ := by
    rw [firstCut_range]
    intro z hz
    rcases hz.1 with hm | h₁ | h₂
    · rcases P.seamTrace_subset hm with h | h | h | h
      · exact h.1
      · exact (hz.2 h).elim
      · exact P.hole₁_subset (subset_filledHull (P.feet₁_subset h))
      · exact P.hole₂_subset (subset_filledHull (P.feet₂_subset h))
    · exact P.hole₁_subset (subset_filledHull (P.cuff₁.range_subset false h₁))
    · exact P.hole₂_subset (subset_filledHull (P.cuff₂.range_subset false h₂))
  intro t ht
  apply hs
  rw [← Path.image_Ioo_eq_range_sdiff_endpoints hi]
  exact mem_image_of_mem _ ht

private theorem initial_trace (P : PlanarPantSeams) (s : Bool) :
    range (firstCut P) ∪ range (P.cuff₀.arc s) = P.walkTrace s false false := by
  simp only [firstCut_range, PlanarPantSeams.walkTrace, union_assoc, union_left_comm, union_comm]

/-- Cut the filled outer domain before removing the two holes. -/
theorem split_outer (P : PlanarPantSeams) :
    (∀ s, IsJordanCurve (P.walkTrace s false false)) ∧
      Disjoint (inside (P.walkTrace false false false)) (inside (P.walkTrace true false false)) ∧
      inside (P.walkTrace false false false) ∪ inside (P.walkTrace true false false) =
        inside P.C₀ \ range (firstCut P) := by
  have hc := P.cuff₀.isJordanCurve
  have hf : frontier (inside P.C₀) = P.C₀ := hc.frontier_filledHull_sdiff
  have ha (s : Bool) : range (P.cuff₀.arc s) ⊆ frontier (inside P.C₀) := by
    rw [hf]
    exact P.cuff₀.range_subset s
  have hJ : IsJordanCurve (frontier (inside P.C₀)) := hf.symm ▸ hc
  have ht := firstCut_isCrosscut P
  refine ⟨fun s => ?_, ?_⟩
  · rw [← initial_trace P s]
    exact ht.isJordanCurve_range_union_range (inside_open hc) (P.cuff₀.injective s) (ha s)
  · rw [← initial_trace P false, ← initial_trace P true]
    exact ht.disjoint_and_union_filledHull_sdiff (inside_open hc) (inside_bounded hc) hJ
      (P.cuff₀.injective false) (P.cuff₀.injective true) (ha false) (ha true) P.cuff₀.inter_eq

end Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.FirstCut
