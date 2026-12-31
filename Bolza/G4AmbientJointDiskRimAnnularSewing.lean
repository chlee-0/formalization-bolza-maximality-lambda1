/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientJointDiskRimEnclosure
public import Bolza.PeakTriple.AnnularHull
import all Bolza.PeakTriple.AnnularHull
import all Bolza.G4AmbientJointDiskRimInitialPaths
import Bolza.G4AmbientJointDiskRimFourMarks
import Bolza.G4TorusSidesJordanBanks

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskRimAnnularSewing

open Set TauCeti
open G4AmbientJointDiskRimCyclicSplices (FourSectorPaths)
open G4AmbientJointDiskRimEnclosure (pushed_cycle_encloses)
open G4AmbientJointDiskRimFourMarks (opposite_marks_of_arms)
open G4AmbientJointDiskRimInitialPaths (first_inter_inner second_inter_inner)
open G4AmbientJointDiskRimPushedCycle (exists_pushed_cycle marks)
open G4TorusSidesJordanBanks (filledHull_marked_banks)
open PeakTriple.AnnularCut (Cut banks)
open PeakTriple.AnnularHull (sectorRim closedAnnulus rim_union banks_subset_annulus)
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain (inside inside_open)

private theorem first_mark_off_inner_hull (P : Cut) {s : unitInterval} (hs : s < 1) :
    P.first.path s ∉ filledHull P.inner := by
  intro hz
  have ha := banks_subset_annulus P (Or.inl (mem_range_self s))
  have hi : P.first.path s ∈ P.inner := Classical.byContradiction fun h => ha.2 ⟨hz, h⟩
  have he := mem_singleton_iff.mp ((first_inter_inner P).subset ⟨mem_range_self s, hi⟩)
  exact hs.ne (P.first.injective (he.trans P.first.path.target.symm))

private theorem second_mark_off_inner_hull (P : Cut) {t : unitInterval} (ht : 0 < t) :
    P.second.path t ∉ filledHull P.inner := by
  intro hz
  have ha := banks_subset_annulus P (Or.inr (mem_range_self t))
  have hi : P.second.path t ∈ P.inner := Classical.byContradiction fun h => ha.2 ⟨hz, h⟩
  have he := mem_singleton_iff.mp ((second_inter_inner P).subset ⟨mem_range_self t, hi⟩)
  exact ht.ne (P.second.injective (P.second.path.source.trans he.symm))

/-- Sew the actual four-arm cycle in its annulus. The enclosed
hull lies inside the outer rim and the sewn rim retains at most
the designated mark on each full arm. -/
theorem sew_in_prepared_annulus (P : Cut) (k j n : Bool) {W T : Set ℂ}
    (hW : IsOpen W) (hWO : W ⊆ inside P.outer) (hIT : P.inner ⊆ T)
    (hcover : inside (sectorRim P k false) ∪ inside (sectorRim P k true) =
      (inside P.outer \ filledHull P.inner) \ banks P)
    {x y v w : ℂ} (p : Path x y) (q : Path v w)
    (hp : p.IsCrosscut (inside (sectorRim P k j)))
    (hq : q.IsCrosscut (inside (sectorRim P k n)))
    (hpq : Disjoint (range p) (range q))
    (s t u e : unitInterval) (hs : s < 1) (ht : 0 < t)
    (hu : u ∈ Ioo (0 : unitInterval) 1) (he : e ∈ Ioo (0 : unitInterval) 1)
    (D : FourSectorPaths W T (closedAnnulus P)
      ((sectorRim P k false ∪ sectorRim P k true) ∪ (range p ∪ range q)))
    (hm : marks D = {P.first.path s, P.second.path t, p u, q e})
    (h₀ : marks D ∩ range P.first.path = {P.first.path s})
    (h₁ : marks D ∩ range P.second.path = {P.second.path t})
    (h₂ : marks D ∩ range p = {p u}) (h₃ : marks D ∩ range q = {q e}) :
    ∃ J : Set ℂ, IsJordanCurve J ∧ J ⊆ W ∧
      filledHull P.inner ⊆ interior (filledHull J) ∧ filledHull J ⊆ inside P.outer ∧
      J ∩ range P.first.path ⊆ {P.first.path s} ∧ J ∩ range P.second.path ⊆ {P.second.path t} ∧
      J ∩ range p ⊆ {p u} ∧ J ∩ range q ⊆ {q e} := by
  let Γ := (sectorRim P k false ∪ sectorRim P k true) ∪ (range p ∪ range q)
  have hsector (i : Bool) : inside (sectorRim P k i) ⊆
      (inside P.outer \ filledHull P.inner) \ banks P := by
    refine Subset.trans ?_ hcover.subset
    cases i
    · exact subset_union_left
    · exact subset_union_right
  have hpu := hsector j (hp.mapsTo_interior hu)
  have hqe := hsector n (hq.mapsTo_interior he)
  obtain ⟨hac, hbd⟩ := opposite_marks_of_arms P s t p q u e hpq hpu.2 hqe.2 hm
  obtain ⟨E⟩ := exists_pushed_cycle D hW
  have hJ := E.jordan hac hbd
  have hI : Disjoint (filledHull P.inner) (marks D) := by
    apply disjoint_left.mpr
    intro z hz hmz
    rcases hm.subset hmz with rfl | rfl | rfl | rfl
    · exact first_mark_off_inner_hull P hs hz
    · exact second_mark_off_inner_hull P ht hz
    · exact hpu.1.2 hz
    · exact hqe.1.2 hz
  have hBanks : banks P ⊆ Γ := by
    change banks P ⊆ (sectorRim P k false ∪ sectorRim P k true) ∪ (range p ∪ range q)
    rw [rim_union P k]
    exact subset_union_left.trans subset_union_left
  have hOuter : P.outer ⊆ Γ := by
    change P.outer ⊆ (sectorRim P k false ∪ sectorRim P k true) ∪ (range p ∪ range q)
    rw [rim_union P k]
    exact subset_union_left.trans (subset_union_right.trans subset_union_left)
  have hOcover : inside P.outer ⊆ filledHull P.inner ∪ closedAnnulus P := by
    intro z hz
    by_cases h : z ∈ filledHull P.inner
    · exact Or.inl h
    · exact Or.inr ⟨hz.1, fun hi => h hi.1⟩
  have hT : filledHull P.inner ∩ closedAnnulus P ⊆ T := by
    intro z hz
    apply hIT
    by_contra h
    exact hz.2.2 ⟨hz.1, h⟩
  have houtside : closedAnnulus P \ inside P.outer ⊆ Γ := by
    intro z hz
    exact hOuter (Classical.byContradiction fun h => hz.2 ⟨hz.1.1, h⟩)
  have hcompact := (filledHull_marked_banks P.innerArcs.isJordanCurve).1
  have hn : (filledHull P.inner).Nonempty := ⟨P.x₁, subset_filledHull P.innerArcs.source_mem⟩
  obtain ⟨hIn, hOut⟩ := pushed_cycle_encloses E hJ hcompact hn
    (inside_open P.outerArcs.isJordanCurve) P.nested hWO hOcover hT houtside hI
  have hits {K : Set ℂ} {a : ℂ} (hK : K ⊆ Γ) (hmK : marks D ∩ K = {a}) :
      E.rim ∩ K ⊆ {a} :=
    fun _ hz => hmK.subset ⟨E.rim_hits_old ⟨hz.1, hK hz.2⟩, hz.2⟩
  exact ⟨E.rim, hJ, E.rim_subset_window, hIn, hOut,
    hits (subset_union_left.trans hBanks) h₀, hits (subset_union_right.trans hBanks) h₁,
    hits (subset_union_left.trans subset_union_right) h₂,
    hits (subset_union_right.trans subset_union_right) h₃⟩

end Bolza.G4AmbientJointDiskRimAnnularSewing
