/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Inputs
import Mathlib.Tactic.Tauto

@[expose] public section

set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Trace

open Set TauCeti
open Domain Inputs

variable (P : PlanarPantSeams)

private theorem openArc₁_disjoint_seams (a : Bool) :
    Disjoint (range (P.cuff₁.arc a) \ {P.x₁, P.y₁}) P.seamTrace := by
  refine Set.disjoint_left.mpr fun z h hz => ?_
  have hc := P.cuff₁.range_subset a h.1
  rcases P.seamTrace_subset hz with hu | h₀ | h₁ | h₂
  · exact Set.disjoint_left.mp P.interior_disjoint_cuff₁ hu hc
  · exact Set.disjoint_left.mp P.cuffs₀₁ (P.feet₀_subset h₀) hc
  · exact h.2 h₁
  · exact Set.disjoint_left.mp P.cuffs₁₂ hc (P.feet₂_subset h₂)

private theorem openArc₂_disjoint_seams (b : Bool) :
    Disjoint (range (P.cuff₂.arc b) \ {P.x₂, P.y₂}) P.seamTrace := by
  refine Set.disjoint_left.mpr fun z h hz => ?_
  have hc := P.cuff₂.range_subset b h.1
  rcases P.seamTrace_subset hz with hu | h₀ | h₁ | h₂
  · exact Set.disjoint_left.mp P.interior_disjoint_cuff₂ hu hc
  · exact Set.disjoint_left.mp P.cuffs₀₂ (P.feet₀_subset h₀) hc
  · exact Set.disjoint_left.mp P.cuffs₁₂ (P.feet₁_subset h₁) hc
  · exact h.2 h₂

private theorem openArc₁_disjoint_rest (s b : Bool) :
    Disjoint (range (P.cuff₁.arc false) \ {P.x₁, P.y₁})
      (P.seamTrace ∪ (range (P.cuff₀.arc s) ∪ range (P.cuff₂.arc b))) := by
  rw [disjoint_union_right, disjoint_union_right]
  exact ⟨openArc₁_disjoint_seams P false,
    P.cuffs₀₁.symm.mono (sdiff_subset.trans (P.cuff₁.range_subset false)) (P.cuff₀.range_subset s),
    P.cuffs₁₂.mono (sdiff_subset.trans (P.cuff₁.range_subset false)) (P.cuff₂.range_subset b)⟩

private theorem openArc₂_disjoint_rest (s a : Bool) :
    Disjoint (range (P.cuff₂.arc false) \ {P.x₂, P.y₂})
      (P.seamTrace ∪ (range (P.cuff₀.arc s) ∪ range (P.cuff₁.arc a))) := by
  rw [disjoint_union_right, disjoint_union_right]
  exact ⟨openArc₂_disjoint_seams P false,
    P.cuffs₀₂.symm.mono (sdiff_subset.trans (P.cuff₂.range_subset false)) (P.cuff₀.range_subset s),
    P.cuffs₁₂.symm.mono (sdiff_subset.trans (P.cuff₂.range_subset false)) (P.cuff₁.range_subset a)⟩

private theorem replacement_arc_disjoint {C : Set ℂ} {x y : ℂ} (A : CuffArcs C x y) :
    Disjoint (range (A.arc true) \ {x, y}) (range (A.arc false)) :=
  Set.disjoint_left.mpr fun _ hB hA => hB.2 (A.inter_eq ▸ ⟨hA, hB.1⟩)

theorem secondArc₁_disjoint_trace (s b : Bool) :
    Disjoint (range (P.cuff₁.arc true) \ {P.x₁, P.y₁}) (P.walkTrace s false b) := by
  unfold PlanarPantSeams.walkTrace
  simp only [disjoint_union_right]
  exact ⟨openArc₁_disjoint_seams P true,
    P.cuffs₀₁.symm.mono (sdiff_subset.trans (P.cuff₁.range_subset true)) (P.cuff₀.range_subset s),
    replacement_arc_disjoint P.cuff₁,
    P.cuffs₁₂.mono (sdiff_subset.trans (P.cuff₁.range_subset true)) (P.cuff₂.range_subset b)⟩

theorem secondArc₂_disjoint_trace (s a : Bool) :
    Disjoint (range (P.cuff₂.arc true) \ {P.x₂, P.y₂}) (P.walkTrace s a false) := by
  unfold PlanarPantSeams.walkTrace
  simp only [disjoint_union_right]
  exact ⟨openArc₂_disjoint_seams P true,
    P.cuffs₀₂.symm.mono (sdiff_subset.trans (P.cuff₂.range_subset true)) (P.cuff₀.range_subset s),
    P.cuffs₁₂.symm.mono (sdiff_subset.trans (P.cuff₂.range_subset true)) (P.cuff₁.range_subset a),
    replacement_arc_disjoint P.cuff₂⟩

private theorem replace_union {x y : ℂ} {A B : Path x y} {R : Set ℂ}
    (h : Disjoint (range A \ {x, y}) R) :
    ((R ∪ range A) \ (range A \ {x, y})) ∪ range B = R ∪ range B := by
  classical
  ext z
  have hz : z ∈ R → z ∉ (range A \ {x, y}) := fun hr ha => Set.disjoint_left.mp h ha hr
  have he : z ∈ ({x, y} : Set ℂ) → z ∈ range B := by
    rintro (rfl | rfl)
    · exact B.source_mem_range
    · exact B.target_mem_range
  simp only [mem_union, mem_sdiff] at *
  tauto

theorem replace_arc₁ (s b : Bool) :
    (P.walkTrace s false b \ (range (P.cuff₁.arc false) \ {P.x₁, P.y₁})) ∪
      range (P.cuff₁.arc true) = P.walkTrace s true b := by
  simpa only [PlanarPantSeams.walkTrace, union_assoc, union_left_comm, union_comm] using
    replace_union (B := P.cuff₁.arc true) (openArc₁_disjoint_rest P s b)

theorem replace_arc₂ (s a : Bool) :
    (P.walkTrace s a false \ (range (P.cuff₂.arc false) \ {P.x₂, P.y₂})) ∪
      range (P.cuff₂.arc true) = P.walkTrace s a true := by
  simpa only [PlanarPantSeams.walkTrace, union_assoc, union_left_comm, union_comm] using
    replace_union (B := P.cuff₂.arc true) (openArc₂_disjoint_rest P s a)

private theorem feet₀_on_seams : ({P.x₀, P.y₀} : Set ℂ) ⊆ P.seamTrace := by
  rintro _ (rfl | rfl)
  · exact Or.inl P.seam₀₁.path.source_mem_range
  · exact Or.inr (Or.inr P.seam₂₀.path.target_mem_range)

private theorem feet₁_on_seams : ({P.x₁, P.y₁} : Set ℂ) ⊆ P.seamTrace := by
  rintro _ (rfl | rfl)
  · exact Or.inl P.seam₀₁.path.target_mem_range
  · exact Or.inr (Or.inl P.seam₁₂.path.source_mem_range)

private theorem feet₂_on_seams : ({P.x₂, P.y₂} : Set ℂ) ⊆ P.seamTrace := by
  rintro _ (rfl | rfl)
  · exact Or.inr (Or.inl P.seam₁₂.path.target_mem_range)
  · exact Or.inr (Or.inr P.seam₂₀.path.source_mem_range)

private theorem complementary_cuff_inter {C : Set ℂ} {x y : ℂ} (A : CuffArcs C x y) (a : Bool) :
    range (A.arc (!a)) ∩ range (A.arc a) = {x, y} := by
  cases a
  · exact (inter_comm _ _).trans A.inter_eq
  · exact A.inter_eq

/-- Complementary walks share exactly the seams, including their endpoints. -/
theorem complementary_trace_inter (a b : Bool) :
    P.walkTrace false (!a) (!b) ∩ P.walkTrace true a b = P.seamTrace := by
  refine Subset.antisymm ?_ (fun _ h => ⟨Or.inl h, Or.inl h⟩)
  intro z hz
  have hd₀₁ (hi : z ∈ P.C₀) (hj : z ∈ P.C₁) : False :=
    Set.disjoint_left.mp P.cuffs₀₁ hi hj
  have hd₀₂ (hi : z ∈ P.C₀) (hj : z ∈ P.C₂) : False :=
    Set.disjoint_left.mp P.cuffs₀₂ hi hj
  have hd₁₂ (hi : z ∈ P.C₁) (hj : z ∈ P.C₂) : False :=
    Set.disjoint_left.mp P.cuffs₁₂ hi hj
  rcases hz.1 with hm | h₀ | h₁ | h₂
  · exact hm
  all_goals rcases hz.2 with hm | h₀' | h₁' | h₂'
  · exact hm
  · exact feet₀_on_seams P (P.cuff₀.inter_eq ▸ ⟨h₀, h₀'⟩)
  · exact (hd₀₁ (P.cuff₀.range_subset false h₀) (P.cuff₁.range_subset a h₁')).elim
  · exact (hd₀₂ (P.cuff₀.range_subset false h₀) (P.cuff₂.range_subset b h₂')).elim
  · exact hm
  · exact (hd₀₁ (P.cuff₀.range_subset true h₀') (P.cuff₁.range_subset (!a) h₁)).elim
  · exact feet₁_on_seams P (complementary_cuff_inter P.cuff₁ a ▸ ⟨h₁, h₁'⟩)
  · exact (hd₁₂ (P.cuff₁.range_subset (!a) h₁) (P.cuff₂.range_subset b h₂')).elim
  · exact hm
  · exact (hd₀₂ (P.cuff₀.range_subset true h₀') (P.cuff₂.range_subset (!b) h₂)).elim
  · exact (hd₁₂ (P.cuff₁.range_subset a h₁') (P.cuff₂.range_subset (!b) h₂)).elim
  · exact feet₂_on_seams P (complementary_cuff_inter P.cuff₂ b ▸ ⟨h₂, h₂'⟩)

end Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Trace
