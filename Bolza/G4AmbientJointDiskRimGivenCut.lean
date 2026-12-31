/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientJointDiskRimCollarSides
public import Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Inputs
import all Bolza.G4AmbientJointDiskRimCollarSides

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskRimGivenCut

open Set TauCeti
open G4AmbientJointDiskRimCollarSides (hull_subset_sector hull_trace_on_rim)
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain (inside inside_open inside_bounded)
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Inputs (CuffArcs)

/-- Read the closed split for the particular complementary arcs used
by the splice. This keeps their labels in the overlap formulas. -/
theorem closed_cut_on {J : Set ℂ} (hJ : IsJordanCurve J)
    {x y : ℂ} (p : Path x y) (hp : p.IsCrosscut (inside J)) (C : CuffArcs J x y) :
    let S (i : Bool) := range p ∪ range (C.arc i)
    filledHull (S false) ∪ filledHull (S true) = filledHull J ∧
      filledHull (S false) ∩ filledHull (S true) = range p ∧
      ∀ i, filledHull (S i) ∩ J = range (C.arc i) := by
  let S (i : Bool) := range p ∪ range (C.arc i)
  have hf : frontier (inside J) = J := hJ.frontier_filledHull_sdiff
  have hB (i : Bool) : range (C.arc i) ⊆ frontier (inside J) := hf.symm ▸ C.range_subset i
  obtain ⟨hd, hu⟩ := hp.disjoint_and_union_filledHull_sdiff (inside_open hJ)
    (inside_bounded hJ) (hf.symm ▸ hJ) (C.injective false) (C.injective true)
    (hB false) (hB true) C.inter_eq
  change Disjoint (inside (S false)) (inside (S true)) at hd
  change inside (S false) ∪ inside (S true) = inside J \ range p at hu
  have hs (i : Bool) : filledHull (S i) ⊆ filledHull J :=
    hull_subset_sector hJ (C.arc i) p (C.range_subset i) hp
  have ht (i : Bool) : filledHull (S i) ∩ J = range (C.arc i) :=
    hull_trace_on_rim hJ (C.arc i) p (C.range_subset i) hp
  refine ⟨?_, ?_, ht⟩
  · refine Subset.antisymm (union_subset (hs false) (hs true)) ?_
    intro z hz
    by_cases hJz : z ∈ J
    · rcases C.union_eq.symm.subset hJz with h | h
      · exact Or.inl ((ht false).symm.subset h).1
      · exact Or.inr ((ht true).symm.subset h).1
    · by_cases h : z ∈ range p
      · exact Or.inl (subset_filledHull (Or.inl h : z ∈ S false))
      · rcases hu.symm.subset ⟨⟨hz, hJz⟩, h⟩ with h₀ | h₁
        · exact Or.inl h₀.1
        · exact Or.inr h₁.1
  · refine Subset.antisymm ?_ (fun z h =>
      ⟨subset_filledHull (Or.inl h : z ∈ S false),
       subset_filledHull (Or.inl h : z ∈ S true)⟩)
    intro z hz
    by_contra hn
    have hJz : z ∈ J := by
      by_contra hj
      have h₀ : z ∈ inside (S false) := ⟨hz.1, by
        rintro (h | h)
        · exact hn h
        · exact hj (C.range_subset false h)⟩
      have h₁ : z ∈ inside (S true) := ⟨hz.2, by
        rintro (h | h)
        · exact hn h
        · exact hj (C.range_subset true h)⟩
      exact disjoint_left.mp hd h₀ h₁
    rcases C.inter_eq.subset ⟨(ht false).subset ⟨hz.1, hJz⟩,
        (ht true).subset ⟨hz.2, hJz⟩⟩ with rfl | rfl
    · exact hn p.source_mem_range
    · exact hn p.target_mem_range

end Bolza.G4AmbientJointDiskRimGivenCut
