/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientJointDiskRimGivenCut
import Bolza.PeakTraceLemmasPathClosure

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskRimSecondCut

open Set TauCeti
open G4AmbientJointDiskRimGivenCut (closed_cut_on)
open PeakTraceLemmasPathClosure (range_subset_closure_of_open_part)
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain (inside inside_open subset_one_side)
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Inputs (CuffArcs)

/-- When the two second-lift arms share an original sector, the
second remains a proper cut in one of the children of the first.
Its open path misses the entire other closed child. -/
theorem second_cut_in_child {J : Set ℂ} (hJ : IsJordanCurve J)
    {x y v w : ℂ} (p : Path x y) (q : Path v w)
    (hp : p.IsCrosscut (inside J)) (hq : q.IsCrosscut (inside J))
    (hdis : Disjoint (range q) (range p))
    (C : CuffArcs J x y) (hS : ∀ j, IsJordanCurve (range p ∪ range (C.arc j))) :
    let S (j : Bool) := range p ∪ range (C.arc j)
    ∃ i : Bool, q.IsCrosscut (inside (S i)) ∧
      Disjoint (q '' Ioo (0 : unitInterval) 1) (filledHull (S (!i))) := by
  let S (j : Bool) := range p ∪ range (C.arc j)
  let K (j : Bool) := filledHull (S j)
  obtain ⟨hcover, hmeet, htrace⟩ := closed_cut_on hJ p hp C
  change K false ∪ K true = _ at hcover
  change K false ∩ K true = _ at hmeet
  have hmid (j : Bool) {z : ℂ} (hz : z ∈ inside J) (hzk : z ∈ K j)
      (hzn : z ∉ range p) : z ∈ inside (S j) :=
    ⟨hzk, fun h => h.elim hzn (fun h' => hz.2 (C.range_subset j h'))⟩
  have hspan : q '' Ioo (0 : unitInterval) 1 ⊆ inside (S false) ∪ inside (S true) := by
    rintro z ⟨t, ht, rfl⟩
    have hi := hq.mapsTo_interior ht
    have hn := disjoint_left.mp hdis (mem_range_self t)
    rcases hcover.symm.subset hi.1 with h | h
    · exact Or.inl (hmid false hi h hn)
    · exact Or.inr (hmid true hi h hn)
  have hd : Disjoint (inside (S false)) (inside (S true)) := disjoint_left.mpr
    fun _ h₀ h₁ => h₀.2 (Or.inl (hmeet.subset ⟨h₀.1, h₁.1⟩))
  have hconn := (isConnected_Ioo (show (0 : unitInterval) < 1 from zero_lt_one)).image
    q q.continuous.continuousOn
  have hmake (i : Bool) (h : q '' Ioo (0 : unitInterval) 1 ⊆ inside (S i)) :
      q.IsCrosscut (inside (S i)) ∧
        Disjoint (q '' Ioo (0 : unitInterval) 1) (K (!i)) := by
    have hr : range q ⊆ K i :=
      (range_subset_closure_of_open_part q (fun t ht => h ⟨t, ht, rfl⟩)).trans
        (hS i).closure_filledHull_sdiff.subset
    have hf : frontier (inside (S i)) = S i := (hS i).frontier_filledHull_sdiff
    have hJf : frontier (inside J) = J := hJ.frontier_filledHull_sdiff
    refine ⟨?_, ?_⟩
    · rw [Path.isCrosscut_def, hf]
      exact ⟨hq.injective,
        Or.inr ((htrace i).subset ⟨hr q.source_mem_range, hJf.subset hq.source_mem_frontier⟩),
        Or.inr ((htrace i).subset ⟨hr q.target_mem_range, hJf.subset hq.target_mem_frontier⟩),
        fun t ht => h ⟨t, ht, rfl⟩⟩
    · have hm : K i ∩ K (!i) = range p := by
        cases i
        · exact hmeet
        · exact (inter_comm _ _).trans hmeet
      exact disjoint_left.mpr fun z hz hk =>
        disjoint_left.mp hdis (image_subset_range _ _ hz) (hm.subset ⟨(h hz).1, hk⟩)
  rcases subset_one_side hconn (inside_open (hS false)) (inside_open (hS true)) hd hspan with h | h
  · exact ⟨false, hmake false h⟩
  · exact ⟨true, hmake true h⟩

/-- A short span of a cut meets an untouched sector only at the
inner foot when its open path misses that sector. -/
theorem initial_span_meet_neighbor {x y : ℂ} (p : Path x y)
    {K T : Set ℂ} (hK : Disjoint (p '' Ioo (0 : unitInterval) 1) K)
    (hx : x ∈ T) {s : unitInterval} (hs : s < 1) :
    (p '' Icc 0 s) ∩ K ⊆ T := by
  rintro z ⟨⟨t, ht, rfl⟩, hz⟩
  rcases eq_or_lt_of_le ht.1 with h | h
  · exact h ▸ (p.source.symm ▸ hx : p 0 ∈ T)
  · exact (disjoint_left.mp hK ⟨t, ⟨h, ht.2.trans_lt hs⟩, rfl⟩ hz).elim

end Bolza.G4AmbientJointDiskRimSecondCut
