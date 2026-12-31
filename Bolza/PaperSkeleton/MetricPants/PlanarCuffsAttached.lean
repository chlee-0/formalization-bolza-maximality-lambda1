/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.PlanarCuffsReference
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.PlanarCuffsAttached

open Set Metric Topology Model Theta
open ThinPartFermi (Plane)
open MetricPants.ActualCollars MetricPants.ActualEnds MetricPants.EndComparison
open MetricPants.CompactCollarCore MetricPants.PlanarCoreCompression MetricPants.PlanarEnds
open MetricPants.PlanarCuffsChart MetricPants.PlanarCuffsReference

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool}

/-- Attach the removed tail to the closed complementary region of its
reference end. The outer reference region is included at index zero. -/
def attachedTail (e : D.side b ≃ₜ interior pantsRegion) (δ : Width)
    (f : Adjacent A b ≃ Fin 3) (i : Fin 3) : Set ℂ :=
  tailImage e δ (f.symm i) ∪ referenceOutside i

theorem tailImage_subset_referenceInterior (e : D.side b ≃ₜ interior pantsRegion)
    (δ : Width) (q : Adjacent A b) : tailImage e δ q ⊆ complexCoordinate '' interior pantsRegion := by
  rw [← range_sideChart e]
  rintro _ ⟨x, _, rfl⟩
  exact mem_range_self x

theorem isOpen_tailImage (e : D.side b ≃ₜ interior pantsRegion) (δ : Width) (q : Adjacent A b) :
    IsOpen (tailImage e δ q) :=
  (sideChart_openEmbedding e).isOpenMap _ ((actualEnds A b).open_tail δ q)

private theorem exists_gap_neighbourhood (e : D.side b ≃ₜ interior pantsRegion)
    (δ : Width) (f : Adjacent A b ≃ Fin 3) (i : Fin 3)
    (hm : Matches (pullback planarEnds e) (actualEnds A b) i (f.symm i)) :
    ∃ w : Width, {p : ℂ | referenceGap i p < min w.val (1 / 16)} ⊆ attachedTail e δ f i := by
  obtain ⟨w, hw⟩ := hm δ
  refine ⟨w, ?_⟩
  intro p hp
  have hp' : referenceGap i p < min w.val (1 / 16) := hp
  by_cases hpos : 0 < referenceGap i p
  · have hP := (mem_referenceInterior_iff p).mpr (fun j => by
        by_cases hj : i = j
        · exact hj ▸ hpos
        · exact other_referenceGap_pos hj (hp'.trans_le (min_le_right _ _)))
    rw [← range_sideChart e] at hP
    obtain ⟨x, rfl⟩ := hP
    apply Or.inl
    refine ⟨x, hw ?_, rfl⟩
    change gap i (e x).val < min w.val (1 / 16)
    simpa only [referenceGap, sideChart, complexCoordinate.symm_apply_apply] using hp'
  · exact Or.inr (le_of_not_gt hpos)

theorem isOpen_attachedTail (e : D.side b ≃ₜ interior pantsRegion)
    (δ : Width) (f : Adjacent A b ≃ Fin 3) (i : Fin 3)
    (hm : Matches (pullback planarEnds e) (actualEnds A b) i (f.symm i)) :
    IsOpen (attachedTail e δ f i) := by
  obtain ⟨w, hw⟩ := exists_gap_neighbourhood e δ f i hm
  have hpos : 0 < min w.val (1 / 16) := lt_min w.property (by positivity)
  have he : attachedTail e δ f i =
      tailImage e δ (f.symm i) ∪ {p : ℂ | referenceGap i p < min w.val (1 / 16)} := by
    apply Subset.antisymm
    · rintro p (hp | hp)
      · exact Or.inl hp
      · exact Or.inr ((show referenceGap i p ≤ 0 from hp).trans_lt hpos)
    · rintro p (hp | hp)
      · exact Or.inl hp
      · exact hw hp
  rw [he]
  exact (isOpen_tailImage e δ _).union (isOpen_lt (continuous_referenceGap i) continuous_const)

private theorem tailImage_disjoint_referenceOutside (e : D.side b ≃ₜ interior pantsRegion)
    (δ : Width) (q : Adjacent A b) (i : Fin 3) :
    Disjoint (tailImage e δ q) (referenceOutside i) :=
  disjoint_left.mpr fun _ ht hr =>
    (not_le_of_gt ((mem_referenceInterior_iff _).mp (tailImage_subset_referenceInterior e δ q ht) i)) hr

theorem pairwise_disjoint_attachedTail (e : D.side b ≃ₜ interior pantsRegion)
    (δ : Width) (f : Adjacent A b ≃ Fin 3) :
    Pairwise (fun i j => Disjoint (attachedTail e δ f i) (attachedTail e δ f j)) := by
  intro i j hij
  apply disjoint_left.mpr
  rintro p (hi | hi) (hj | hj)
  · obtain ⟨x, hx, rfl⟩ := hi
    obtain ⟨y, hy, he⟩ := hj
    have hyx : y = x := (sideChart_openEmbedding e).injective he
    have hx' : x ∈ actualTail A b δ (f.symm j) := hyx ▸ hy
    exact disjoint_left.mp ((actualEnds A b).disjoint δ (fun h => hij (f.symm.injective h)))
      hx hx'
  · exact disjoint_left.mp (tailImage_disjoint_referenceOutside e δ (f.symm i) j) hi hj
  · exact disjoint_left.mp (tailImage_disjoint_referenceOutside e δ (f.symm j) i) hj hi
  · have hi' : referenceGap i p ≤ 0 := hi
    have hj' : referenceGap j p ≤ 0 := hj
    exact (not_le_of_gt (other_referenceGap_pos hij (hi'.trans_lt (by positivity)))) hj'

theorem core_eq_compl_iUnion_attachedTail (e : D.side b ≃ₜ interior pantsRegion)
    (δ : Width) (f : Adjacent A b ≃ Fin 3) :
    core A b e δ = (⋃ i, attachedTail e δ f i)ᶜ := by
  have he : core A b e δ = sideChart e '' sideCore A b δ := by
    rw [core, planarCore, image_image] <;> rfl
  rw [he]
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩ hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    rcases hi with ht | hr
    · obtain ⟨y, hy, he⟩ := ht
      have hyx : y = x := (sideChart_openEmbedding e).injective he
      have hx' : x ∈ actualTail A b δ (f.symm i) := hyx ▸ hy
      exact hx (mem_iUnion.mpr ⟨f.symm i, hx'⟩)
    · have hpants : sideChart e x ∈ complexCoordinate '' interior pantsRegion := by
        rw [← range_sideChart e]
        exact mem_range_self x
      exact (not_le_of_gt ((mem_referenceInterior_iff _).mp hpants i)) hr
  · intro hp
    have hpants : p ∈ complexCoordinate '' interior pantsRegion :=
      (mem_referenceInterior_iff p).mpr fun i => lt_of_not_ge fun hi =>
        hp (mem_iUnion.mpr ⟨i, Or.inr hi⟩)
    rw [← range_sideChart e] at hpants
    obtain ⟨x, rfl⟩ := hpants
    refine ⟨x, ?_, rfl⟩
    intro ht
    obtain ⟨q, hq⟩ := mem_iUnion.mp ht
    apply hp
    refine mem_iUnion.mpr ⟨f q, Or.inl ⟨x, ?_, rfl⟩⟩
    rw [f.symm_apply_apply]
    exact hq

theorem attachedTail_bounded_inner (e : D.side b ≃ₜ interior pantsRegion)
    (δ : Width) (f : Adjacent A b ≃ Fin 3) {i : Fin 3} (hi : i ≠ 0) :
    Bornology.IsBounded (attachedTail e δ f i) := by
  have hK := (isCompact_closedBall (0 : Plane) 3).image complexCoordinate.continuous
  apply hK.isBounded.subset
  intro p hp
  apply pos_outer_referenceGap_subset
  rcases hp with ht | hr
  · exact (mem_referenceInterior_iff p).mp (tailImage_subset_referenceInterior e δ (f.symm i) ht) 0
  · have hg : referenceGap i p ≤ 0 := hr
    exact other_referenceGap_pos hi (hg.trans_lt (by positivity))

theorem compact_compl_attachedTail_outer (e : D.side b ≃ₜ interior pantsRegion)
    (δ : Width) (f : Adjacent A b ≃ Fin 3)
    (hm : Matches (pullback planarEnds e) (actualEnds A b) 0 (f.symm 0)) :
    IsCompact (attachedTail e δ f 0)ᶜ := by
  have hK := (isCompact_closedBall (0 : Plane) 3).image complexCoordinate.continuous
  apply hK.of_isClosed_subset (isOpen_attachedTail e δ f 0 hm).isClosed_compl
  intro p hp
  apply pos_outer_referenceGap_subset
  change 0 < referenceGap 0 p
  exact lt_of_not_ge (fun hr => hp (Or.inr (show p ∈ referenceOutside 0 from hr)))

end Bolza.PaperSkeleton.MetricPants.PlanarCuffsAttached
