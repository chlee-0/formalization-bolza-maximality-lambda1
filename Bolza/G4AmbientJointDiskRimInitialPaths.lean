/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakTriple.AnnularJordan
import Bolza.G4AmbientJointDiskRimFootSpans
import all Bolza.G4TorusSidesCrosscutTrim

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskRimInitialPaths

open Set TauCeti
open G4AmbientJointDiskRimFootSpans (exists_initial_span exists_final_span)
open G4TorusSidesCrosscutTrim (subpath_injective)
open PeakTriple.AnnularCut (Cut banks)
open PeakTriple.AnnularJordan (walk)
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Inputs (Seam)

private theorem first_inter_inner (P : Cut) :
    range P.first.path ∩ P.inner = {P.x₁} := by
  apply P.first.inter_target
  · exact disjoint_left.mpr fun _ hz h => hz.2 (subset_filledHull h)
  · exact fun h => (P.nested (subset_filledHull h)).2 P.outerArcs.source_mem
  · exact P.innerArcs.source_mem

private theorem second_inter_inner (P : Cut) :
    range P.second.path ∩ P.inner = {P.y₁} := by
  apply P.second.inter_source
  · exact disjoint_left.mpr fun _ hz h => hz.2 (subset_filledHull h)
  · exact P.innerArcs.target_mem
  · exact fun h => (P.nested (subset_filledHull h)).2 P.outerArcs.target_mem

private theorem marked_path {x y : ℂ} (p : Path x y) {s t : unitInterval}
    (hst : s < t) {x' y' : ℂ} (hs : x' = p s) (ht : y' = p t)
    (hi : Function.Injective p) :
    Function.Injective ((p.subpath s t).cast hs ht) ∧
      range ((p.subpath s t).cast hs ht) = p '' Icc s t := by
  simp only [Path.cast_coe]
  exact ⟨subpath_injective p hi hst, Path.range_subpath_of_le p s t hst.le⟩

/-- The two first seams have common marks for both initial sectors.
In either sector join the two retained seam spans to the selected
inner rim arc. These paths give the boundary paths before cutting
along the arms of the second lift. -/
theorem exists_initial_sector_paths (P : Cut) {W : Set ℂ}
    (hW : IsOpen W) (hIW : P.inner ⊆ W) :
    ∃ (s t : unitInterval) (a : Bool → Path (P.first.path s) (P.second.path t)),
      0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧
      ∀ i, Function.Injective (a i) ∧ range (a i) ⊆ W ∧
        (∀ j, range (a i) ⊆ walk P j i) ∧
        range (a i) =
          (P.first.path '' Icc s 1 ∪ range (P.innerArcs.arc i)) ∪
            P.second.path '' Icc 0 t := by
  obtain ⟨s, hs₀, hs₁, hsW⟩ := exists_final_span P.first.path hW
    (hIW P.innerArcs.source_mem)
  obtain ⟨t, ht₀, ht₁, htW⟩ := exists_initial_span P.second.path hW
    (hIW P.innerArcs.target_mem)
  let p := (P.first.path.subpath s 1).cast rfl P.first.path.target.symm
  let q := (P.second.path.subpath 0 t).cast P.second.path.source.symm rfl
  have hp : Function.Injective p ∧ range p = P.first.path '' Icc s 1 :=
    marked_path P.first.path hs₁ rfl P.first.path.target.symm P.first.injective
  have hq : Function.Injective q ∧ range q = P.second.path '' Icc 0 t :=
    marked_path P.second.path ht₀ P.second.path.source.symm rfl P.second.injective
  have hps : range p ⊆ range P.first.path := by
    rw [hp.2]
    exact image_subset_range _ _
  have hqs : range q ⊆ range P.second.path := by
    rw [hq.2]
    exact image_subset_range _ _
  let a (i : Bool) := (p.trans (P.innerArcs.arc i)).trans q
  refine ⟨s, t, a, hs₀, hs₁, ht₀, ht₁, fun i => ?_⟩
  have hpi : range p ∩ range (P.innerArcs.arc i) = {P.x₁} := by
    refine Subset.antisymm ?_ ?_
    · exact (inter_subset_inter hps (P.innerArcs.range_subset i)).trans
        (first_inter_inner P).subset
    · rintro _ rfl
      exact ⟨p.target_mem_range, (P.innerArcs.arc i).source_mem_range⟩
  have hqi : range (P.innerArcs.arc i) ∩ range q = {P.y₁} := by
    refine Subset.antisymm ?_ ?_
    · intro z hz
      exact (second_inter_inner P).subset ⟨hqs hz.2, P.innerArcs.range_subset i hz.1⟩
    · rintro _ rfl
      exact ⟨(P.innerArcs.arc i).target_mem_range, q.source_mem_range⟩
  have he : range (a i) = (range p ∪ range (P.innerArcs.arc i)) ∪ range q := by
    simp only [a, Path.trans_range]
  refine ⟨Path.injective_trans_trans hp.1 (P.innerArcs.injective i) hq.1
    hpi hqi (P.disjoint.mono hps hqs), ?_, ?_, ?_⟩
  · rw [he, hp.2, hq.2]
    exact union_subset (union_subset hsW ((P.innerArcs.range_subset i).trans hIW)) htW
  · intro j
    rw [he]
    rintro z ((hz | hz) | hz)
    · exact Or.inl (Or.inl (Or.inl (hps hz)))
    · exact Or.inl (Or.inr hz)
    · exact Or.inl (Or.inl (Or.inr (hqs hz)))
  · rw [he, hp.2, hq.2]

end Bolza.G4AmbientJointDiskRimInitialPaths
