/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakTriple.AnnularCut
public import Bolza.G4TorusSidesReturnSpan

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskRimSectorCut

open Set TauCeti
open PeakTriple.AnnularCut (exists_rim_arcs)
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain (inside inside_open inside_bounded)
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Inputs (CuffArcs)
open G4TorusSidesReturnSpan (spanPath range_spanPath injective_spanPath)

/-- Read either of the second lift's sector spans as a proper
crosscut of its assigned Jordan sector. Its feet are unchanged. -/
theorem span_is_sector_crosscut (G : C(ℝ, ℂ)) (hi : Function.Injective G)
    {a b : ℝ} (hab : a < b) {J : Set ℂ} (hJ : IsJordanCurve J)
    (ha : G a ∈ J) (hb : G b ∈ J) (hopen : G '' Ioo a b ⊆ inside J) :
    (spanPath G a b).IsCrosscut (inside J) := by
  have hs := injective_spanPath G hi hab.ne
  have hf : frontier (inside J) = J := hJ.frontier_filledHull_sdiff
  rw [Path.isCrosscut_def, hf]
  refine ⟨hs, ha, hb, fun t ht => ?_⟩
  have hz : spanPath G a b t ∈ range (spanPath G a b) \ {G a, G b} := by
    rw [← Path.image_Ioo_eq_range_sdiff_endpoints hs]
    exact mem_image_of_mem _ ht
  rw [range_spanPath, uIcc_of_le hab.le] at hz
  obtain ⟨u, hu, he⟩ := hz.1
  have ha' : a ≠ u := fun h => hz.2 (Or.inl (he.symm.trans (congrArg G h.symm)))
  have hb' : u ≠ b := fun h => hz.2 (Or.inr (he.symm.trans (congrArg G h)))
  exact hopen ⟨u, ⟨lt_of_le_of_ne hu.1 ha', lt_of_le_of_ne hu.2 hb'⟩, he⟩

/-- Cut the assigned sector along one outgoing arm. The new rims
keep the two complementary arcs of the original sector rim. -/
theorem split_sector {J : Set ℂ} (hJ : IsJordanCurve J)
    {a b : ℂ} (hne : a ≠ b) (p : Path a b) (hp : p.IsCrosscut (inside J)) :
    ∃ C : CuffArcs J a b,
      let R := fun i => range p ∪ range (C.arc i)
      (∀ i, IsJordanCurve (R i)) ∧
        Disjoint (inside (R false)) (inside (R true)) ∧
        inside (R false) ∪ inside (R true) = inside J \ range p := by
  have hf : frontier (inside J) = J := hJ.frontier_filledHull_sdiff
  have ha := (show a ∈ frontier (inside J) from hp.source_mem_frontier)
  have hb := (show b ∈ frontier (inside J) from hp.target_mem_frontier)
  obtain ⟨C⟩ := exists_rim_arcs hJ (hf.subset ha) (hf.subset hb) hne
  have hC (i : Bool) : range (C.arc i) ⊆ frontier (inside J) := by
    rw [hf]
    exact C.range_subset i
  exact ⟨C, fun i => hp.isJordanCurve_range_union_range (inside_open hJ) (C.injective i)
    (hC i), hp.disjoint_and_union_filledHull_sdiff (inside_open hJ) (inside_bounded hJ)
    (hf.symm ▸ hJ) (C.injective false) (C.injective true) (hC false) (hC true) C.inter_eq⟩

private theorem hull_eq_inside_union (J : Set ℂ) : filledHull J = inside J ∪ J := by
  apply Subset.antisymm
  · intro z hz
    by_cases hj : z ∈ J
    · exact Or.inr hj
    · exact Or.inl ⟨hz, hj⟩
  · rintro z (hz | hz)
    · exact hz.1
    · exact subset_filledHull hz

/-- The closed pieces of a sector cut cover the old hull, meet only
along the cut, and retain exactly their respective old boundary arcs. -/
theorem split_sector_closed {J : Set ℂ} (hJ : IsJordanCurve J)
    {a b : ℂ} (hne : a ≠ b) (p : Path a b) (hp : p.IsCrosscut (inside J)) :
    ∃ C : CuffArcs J a b,
      let R := fun i => range p ∪ range (C.arc i)
      (∀ i, IsJordanCurve (R i)) ∧
        filledHull (R false) ∪ filledHull (R true) = filledHull J ∧
        filledHull (R false) ∩ filledHull (R true) = range p ∧
        (∀ i, filledHull (R i) ∩ J = range (C.arc i)) := by
  obtain ⟨C, hR, hd, hu⟩ := split_sector hJ hne p hp
  let R (i : Bool) := range p ∪ range (C.arc i)
  change inside (R false) ∪ inside (R true) = _ at hu
  have hins (i : Bool) : inside (R i) ⊆ inside J \ range p := by
    refine Subset.trans ?_ hu.subset
    cases i
    · exact subset_union_left
    · exact subset_union_right
  have hpr : range p ⊆ filledHull J := by
    rw [← hJ.closure_filledHull_sdiff]
    exact hp.range_subset_closure
  have hsub (i : Bool) : filledHull (R i) ⊆ filledHull J := by
    rw [hull_eq_inside_union (R i)]
    exact union_subset (fun _ h => (hins i h).1.1)
      (union_subset hpr ((C.range_subset i).trans subset_filledHull))
  refine ⟨C, hR, ?_, ?_, ?_⟩
  · apply Subset.antisymm (union_subset (hsub false) (hsub true))
    rw [hull_eq_inside_union J]
    rintro z (hz | hz)
    · by_cases h : z ∈ range p
      · exact Or.inl (subset_filledHull (Or.inl h : z ∈ R false))
      · rcases hu.symm.subset ⟨hz, h⟩ with h₀ | h₁
        · exact Or.inl h₀.1
        · exact Or.inr h₁.1
    · rcases C.union_eq.symm.subset hz with h₀ | h₁
      · exact Or.inl (subset_filledHull (Or.inr h₀ : z ∈ R false))
      · exact Or.inr (subset_filledHull (Or.inr h₁ : z ∈ R true))
  · change filledHull (R false) ∩ filledHull (R true) = _
    rw [hull_eq_inside_union (R false), hull_eq_inside_union (R true)]
    refine Subset.antisymm ?_ (fun _ h => ⟨Or.inr (Or.inl h), Or.inr (Or.inl h)⟩)
    rintro z ⟨hz | hz, hw | hw⟩
    · exact (disjoint_left.mp hd hz hw).elim
    · exact (hw.elim (hins false hz).2 (fun h => (hins false hz).1.2 (C.range_subset true h))).elim
    · exact (hz.elim (hins true hw).2 (fun h => (hins true hw).1.2 (C.range_subset false h))).elim
    · rcases hz with h | h
      · exact h
      · rcases hw with h' | h'
        · exact h'
        · rcases C.inter_eq.subset ⟨h, h'⟩ with rfl | rfl
          · exact p.source_mem_range
          · exact p.target_mem_range
  · intro i
    have hf : frontier (inside J) = J := hJ.frontier_filledHull_sdiff
    have ha : range (C.arc i) ⊆ frontier (inside J) :=
      hf.symm ▸ C.range_subset i
    have he := hp.filledHull_range_union_range_inter_frontier
      (inside_open hJ) (inside_bounded hJ) (hf.symm ▸ hJ) ha
    rw [hf] at he
    exact he

end Bolza.G4AmbientJointDiskRimSectorCut
