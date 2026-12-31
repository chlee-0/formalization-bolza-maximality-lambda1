/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Hole
import all Bolza.PaperSkeleton.Straightening.AnnulusCrosscutOrder

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskRimCollarSides

open Set TauCeti
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain (inside inside_open inside_bounded)
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Hole (excise_hole)
open PaperSkeleton.Straightening.AnnulusCrosscutOrder (filledHull_mono_jordan)

private theorem hull_subset_sector {J : Set ℂ} (hJ : IsJordanCurve J)
    {x y : ℂ} (a p : Path x y) (ha : range a ⊆ J)
    (hp : p.IsCrosscut (inside J)) : filledHull (range p ∪ range a) ⊆ filledHull J := by
  apply filledHull_mono_jordan hJ
  refine union_subset ?_ (ha.trans subset_filledHull)
  have hc : closure (inside J) = filledHull J := hJ.closure_filledHull_sdiff
  exact hp.range_subset_closure.trans hc.subset

private theorem hull_trace_on_rim {J : Set ℂ} (hJ : IsJordanCurve J)
    {x y : ℂ} (a p : Path x y) (ha : range a ⊆ J)
    (hp : p.IsCrosscut (inside J)) :
    filledHull (range p ∪ range a) ∩ J = range a := by
  have hf : frontier (inside J) = J := hJ.frontier_filledHull_sdiff
  have ht := hp.filledHull_range_union_range_inter_frontier (inside_open hJ)
    (inside_bounded hJ) (hf.symm ▸ hJ) (hf.symm ▸ ha)
  rw [hf] at ht
  exact ht

/-- The side of a collar cut adjacent to the old boundary path has
that exact trace on the old rim. The complementary closed side
meets it along the new cut and has no other points of the old path. -/
theorem collar_sides {J : Set ℂ} (hJ : IsJordanCurve J)
    {x y : ℂ} (a p : Path x y) (hai : Function.Injective a) (ha : range a ⊆ J)
    (hp : p.IsCrosscut (inside J)) :
    ∃ b : Path x y,
      let L := filledHull (range p ∪ range a)
      let H := filledHull (range p ∪ range b)
      IsJordanCurve (range p ∪ range a) ∧ IsJordanCurve (range p ∪ range b) ∧
        L ∪ H = filledHull J ∧ L ∩ H = range p ∧
        L ∩ J = range a ∧ H ∩ range a ⊆ range p := by
  have hf : frontier (inside J) = J := hJ.frontier_filledHull_sdiff
  have ha' : range a ⊆ frontier (inside J) := hf.symm ▸ ha
  have hJ' : IsJordanCurve (frontier (inside J)) := hf.symm ▸ hJ
  let L := filledHull (range p ∪ range a)
  have hL := hull_subset_sector hJ a p ha hp
  have hLa := hull_trace_on_rim hJ a p ha hp
  have hLo : inside (range p ∪ range a) ⊆ inside J := by
    intro z hz
    refine ⟨hL hz.1, ?_⟩
    intro h
    exact hz.2 (Or.inr (hLa.subset ⟨hz.1, h⟩))
  obtain ⟨b, _, hab, hmeet, hbJ, _, hHo, _, hcover⟩ :=
    excise_hole a p (inside_open hJ) (inside_bounded hJ) hJ' hai ha' hp hLo
  have hab' : range a ∪ range b = J := hab.trans hf
  have hb : range b ⊆ J := subset_union_right.trans hab'.subset
  let H := filledHull (range p ∪ range b)
  have hH := hull_subset_sector hJ b p hb hp
  have hHb := hull_trace_on_rim hJ b p hb hp
  have hHa : H ∩ range a ⊆ range p := by
    intro z hz
    have hz' := hmeet.subset ⟨hz.2, hHb.subset ⟨hz.1, ha hz.2⟩⟩
    rcases hz' with rfl | rfl
    · exact p.source_mem_range
    · exact p.target_mem_range
  refine ⟨b, hp.isJordanCurve_range_union_range (inside_open hJ) hai ha', hbJ,
    ?_, ?_, hLa, hHa⟩
  · refine Subset.antisymm (union_subset hL hH) ?_
    intro z hz
    by_cases hzJ : z ∈ J
    · rcases hab'.symm.subset hzJ with h | h
      · exact Or.inl (subset_filledHull (Or.inr h : z ∈ range p ∪ range a))
      · exact Or.inr (subset_filledHull (Or.inr h : z ∈ range p ∪ range b))
    · by_cases hzp : z ∈ range p
      · exact Or.inl (subset_filledHull (Or.inl hzp : z ∈ range p ∪ range a))
      · rcases hcover.symm.subset ⟨⟨hz, hzJ⟩, hzp⟩ with h | h
        · exact Or.inl h.1
        · exact Or.inr h.1
  · refine Subset.antisymm ?_ ?_
    · intro z hz
      by_cases hzH : z ∈ range p ∪ range b
      · rcases hzH with h | h
        · exact h
        · exact hHa ⟨hz.2, hLa.subset ⟨hz.1, hb h⟩⟩
      · exact ((hHo.subset ⟨hz.2, hzH⟩).2 hz.1).elim
    · exact fun z hz => ⟨subset_filledHull (Or.inl hz : z ∈ range p ∪ range a),
        subset_filledHull (Or.inl hz : z ∈ range p ∪ range b)⟩

end Bolza.G4AmbientJointDiskRimCollarSides
