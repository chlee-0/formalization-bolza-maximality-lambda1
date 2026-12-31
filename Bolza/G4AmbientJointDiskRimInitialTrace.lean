/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientJointDiskRimInitialPaths
public import Bolza.PeakTriple.AnnularHull
import all Bolza.PeakTriple.AnnularHull
import all Bolza.G4AmbientJointDiskRimInitialPaths

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskRimInitialTrace

open Set TauCeti
open G4AmbientJointDiskRimInitialPaths (first_inter_inner second_inter_inner)
open PeakTriple.AnnularCut (Cut banks)
open PeakTriple.AnnularHull (sectorRim rimChoice closedAnnulus filledHull_union_rim rim_union annulus_cover)
open PeakTriple.AnnularJordan (walk_inter_inner)
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain (inside)

private theorem banks_in_sector (P : Cut) (k j : Bool) :
    banks P ⊆ filledHull (sectorRim P k j) :=
  fun _ hz => subset_filledHull (Or.inl (Or.inl hz))

/-- Read the closed sectors using the exact sector choice of the
actual arm placement. Both marked initial spans belong to both
sectors, and each closed sector contains exactly its own inner arc. -/
theorem initial_hull_traces (P : Cut) (k : Bool)
    (hcover : inside (sectorRim P k false) ∪ inside (sectorRim P k true) =
      (inside P.outer \ filledHull P.inner) \ banks P)
    (s t : unitInterval) (hs : s < 1) (ht : 0 < t) :
    let K (j : Bool) := filledHull (sectorRim P k j)
    let V := P.first.path '' Icc s 1
    let Z := P.second.path '' Icc 0 t
    let T := (V ∪ P.inner) ∪ Z
    K false ∪ K true = closedAnnulus P ∧
      (∀ j, T ∩ K j = (V ∪ range (P.innerArcs.arc (rimChoice k j))) ∪ Z) ∧
      P.first.path s ∉ P.inner ∧ P.second.path t ∉ P.inner := by
  let K (j : Bool) := filledHull (sectorRim P k j)
  let V := P.first.path '' Icc s 1
  let Z := P.second.path '' Icc 0 t
  have hside (j : Bool) : inside (sectorRim P k j) ⊆
      (inside P.outer \ filledHull P.inner) \ banks P := by
    refine Subset.trans ?_ hcover.subset
    cases j
    · exact subset_union_left
    · exact subset_union_right
  have hI (j : Bool) : P.inner ∩ K j = range (P.innerArcs.arc (rimChoice k j)) := by
    rw [inter_comm]
    change filledHull (sectorRim P k j) ∩ P.inner = _
    rw [filledHull_union_rim, union_inter_distrib_right]
    have hd : Disjoint (inside (sectorRim P k j)) P.inner := disjoint_left.mpr
      fun _ h hz => (hside j h).1.2 (subset_filledHull hz)
    rw [hd.inter_eq, empty_union]
    exact walk_inter_inner P j (rimChoice k j)
  have hV (j : Bool) : V ⊆ K j := fun _ hz =>
    banks_in_sector P k j (Or.inl (image_subset_range _ _ hz))
  have hZ (j : Bool) : Z ⊆ K j := fun _ hz =>
    banks_in_sector P k j (Or.inr (image_subset_range _ _ hz))
  refine ⟨?_, fun j => ?_, ?_, ?_⟩
  · change filledHull (sectorRim P k false) ∪ filledHull (sectorRim P k true) = _
    rw [filledHull_union_rim (J := sectorRim P k false),
      filledHull_union_rim (J := sectorRim P k true)]
    calc
      _ = (inside (sectorRim P k false) ∪ inside (sectorRim P k true)) ∪
          (sectorRim P k false ∪ sectorRim P k true) := by ac_rfl
      _ = _ := (congrArg₂ Set.union hcover (rim_union P k)).trans (annulus_cover P)
  · change ((V ∪ P.inner) ∪ Z) ∩ K j = _
    rw [union_inter_distrib_right, union_inter_distrib_right,
      inter_eq_left.mpr (hV j), inter_eq_left.mpr (hZ j), hI j]
  · intro h
    have he := mem_singleton_iff.mp ((first_inter_inner P).subset ⟨mem_range_self s, h⟩)
    exact hs.ne (P.first.injective (he.trans P.first.path.target.symm))
  · intro h
    have he := mem_singleton_iff.mp ((second_inter_inner P).subset ⟨mem_range_self t, h⟩)
    exact ht.ne (P.second.injective (P.second.path.source.trans he.symm))

/-- Each of the inner feet is an interior parameter of either old
sector path, since the path contains its whole inner arc and both
seam marks are exterior to the inner rim. -/
theorem foot_parameter (P : Cut) {l r x : ℂ} (a : Path l r) (j : Bool)
    (ha : range (P.innerArcs.arc j) ⊆ range a) (hl : l ∉ P.inner) (hr : r ∉ P.inner)
    (hx : x ∈ ({P.x₁, P.y₁} : Set ℂ)) :
    ∃ u : unitInterval, 0 < u ∧ u < 1 ∧ a u = x := by
  have hx' : x ∈ range (P.innerArcs.arc j) := by
    rcases hx with rfl | rfl
    · exact (P.innerArcs.arc j).source_mem_range
    · exact (P.innerArcs.arc j).target_mem_range
  have hxI := P.innerArcs.range_subset j hx'
  obtain ⟨u, hu⟩ := ha hx'
  refine ⟨u, lt_of_le_of_ne u.property.1 ?_, lt_of_le_of_ne u.property.2 ?_, hu⟩
  · intro he
    subst u
    exact hl (a.source ▸ (hu.symm ▸ hxI : a 0 ∈ P.inner))
  · intro he
    subst u
    exact hr (a.target ▸ (hu.symm ▸ hxI : a 1 ∈ P.inner))

end Bolza.G4AmbientJointDiskRimInitialTrace
