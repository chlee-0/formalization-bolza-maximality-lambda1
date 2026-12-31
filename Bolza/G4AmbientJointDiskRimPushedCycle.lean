/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientJointDiskRimCollaredCell
import Bolza.G4AmbientJointDiskRimSewing

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskRimPushedCycle

open Set TauCeti
open G4AmbientJointDiskRimCollaredCell (CollaredCell exists_collared_cell)
open G4AmbientJointDiskRimCyclicSplices (FourSectorPaths hull_overlap_on_rims)
open G4AmbientJointDiskRimSewing (sew_four_arcs)
open G4AmbientJointDiskRimSpliceCells (SectorPath)
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain (inside)

/-- The four collar cuts of the prepared cycle. -/
structure PushedCycle {W T Ω Γ : Set ℂ} (D : FourSectorPaths W T Ω Γ) where
  first : CollaredCell D.first
  second : CollaredCell D.second
  third : CollaredCell D.third
  fourth : CollaredCell D.fourth

/-- Push every boundary path separately, with the shared marks fixed. -/
theorem exists_pushed_cycle {W T Ω Γ : Set ℂ} (D : FourSectorPaths W T Ω Γ)
    (hW : IsOpen W) : Nonempty (PushedCycle D) := by
  obtain ⟨a⟩ := exists_collared_cell D.first hW
  obtain ⟨b⟩ := exists_collared_cell D.second hW
  obtain ⟨c⟩ := exists_collared_cell D.third hW
  obtain ⟨d⟩ := exists_collared_cell D.fourth hW
  exact ⟨⟨a, b, c, d⟩⟩

def PushedCycle.rim {W T Ω Γ : Set ℂ} {D : FourSectorPaths W T Ω Γ}
    (E : PushedCycle D) : Set ℂ :=
  (range E.first.arc ∪ range E.second.arc) ∪ (range E.third.arc ∪ range E.fourth.arc)

def marks {W T Ω Γ : Set ℂ} (D : FourSectorPaths W T Ω Γ) : Set ℂ :=
  {D.a, D.b, D.c, D.d}

private theorem common_points_are_marks {W T : Set ℂ} {a b c d z : ℂ}
    {A : SectorPath W T a b} {B : SectorPath W T c d}
    (p : CollaredCell A) (q : CollaredCell B) (h : Disjoint (inside A.rim) (inside B.rim))
    (hp : z ∈ range p.arc) (hq : z ∈ range q.arc) :
    z ∈ ({a, b} : Set ℂ) ∧ z ∈ ({c, d} : Set ℂ) := by
  have hz := (hull_overlap_on_rims A.jordan B.jordan h)
    ⟨p.arc_subset_hull hp, q.arc_subset_hull hq⟩
  exact ⟨p.rim_hits ⟨hp, hz.1⟩, q.rim_hits ⟨hq, hz.2⟩⟩

private theorem ends_ne {a b : ℂ} (p : Path a b) (hi : Function.Injective p) : a ≠ b := by
  intro h
  exact zero_ne_one (hi (p.source.trans (h.trans p.target.symm)))

private theorem adjacent_marks_ne {W T Ω Γ : Set ℂ} {D : FourSectorPaths W T Ω Γ}
    (E : PushedCycle D) : D.a ≠ D.b ∧ D.b ≠ D.c ∧ D.c ≠ D.d ∧ D.d ≠ D.a :=
  ⟨ends_ne E.first.arc E.first.cut.injective, ends_ne E.second.arc E.second.cut.injective,
    ends_ne E.third.arc E.third.cut.injective, ends_ne E.fourth.arc E.fourth.cut.injective⟩

/-- The four new arcs meet only at their cyclic marks. They therefore
sew into a Jordan rim in the supplied window. -/
theorem PushedCycle.jordan {W T Ω Γ : Set ℂ} {D : FourSectorPaths W T Ω Γ}
    (E : PushedCycle D) (hac : D.a ≠ D.c) (hbd : D.b ≠ D.d) :
    IsJordanCurve E.rim := by
  obtain ⟨hab, hbc, hcd, hda⟩ := adjacent_marks_ne E
  let p := E.first.arc
  let q := E.second.arc
  let r := E.fourth.arc.symm
  let s := E.third.arc.symm
  have hr : range r = range E.fourth.arc := Path.symm_range _
  have hs : range s = range E.third.arc := Path.symm_range _
  have h₁₂ z (hp : z ∈ range p) (hq : z ∈ range q) : z = D.b := by
    have h := common_points_are_marks E.first E.second D.disjoint_first_second hp hq
    rcases h.1 with rfl | rfl
    · rcases h.2 with h | h
      · exact (hab h).elim
      · exact (hac (mem_singleton_iff.mp h)).elim
    · rfl
  have h₄₃ z (hp : z ∈ range r) (hq : z ∈ range s) : z = D.d := by
    have h := common_points_are_marks E.fourth E.third D.disjoint_third_fourth.symm
      (hr.subset hp) (hs.subset hq)
    rcases h.1 with rfl | rfl
    · rfl
    · rcases h.2 with h | h
      · exact (hac h).elim
      · exact (hda (mem_singleton_iff.mp h).symm).elim
  have h₁₄ z (hp : z ∈ range p) (hq : z ∈ range r) : z = D.a := by
    have h := common_points_are_marks E.first E.fourth D.disjoint_first_fourth hp (hr.subset hq)
    rcases h.1 with rfl | rfl
    · rfl
    · rcases h.2 with h | h
      · exact (hbd h).elim
      · exact (hab (mem_singleton_iff.mp h).symm).elim
  have h₂₃ z (hp : z ∈ range q) (hq : z ∈ range s) : z = D.c := by
    have h := common_points_are_marks E.second E.third D.disjoint_second_third hp (hs.subset hq)
    rcases h.1 with rfl | rfl
    · rcases h.2 with h | h
      · exact (hbc h).elim
      · exact (hbd (mem_singleton_iff.mp h)).elim
    · rfl
  have h₁₃ : Disjoint (range p) (range s) := disjoint_left.mpr fun z hp hq => by
    have h := common_points_are_marks E.first E.third D.disjoint_first_third hp (hs.subset hq)
    rcases h.1 with rfl | rfl
    · rcases h.2 with h | h
      · exact hac h
      · exact hda (mem_singleton_iff.mp h).symm
    · rcases h.2 with h | h
      · exact hbc h
      · exact hbd (mem_singleton_iff.mp h)
  have h₂₄ : Disjoint (range q) (range r) := disjoint_left.mpr fun z hp hq => by
    have h := common_points_are_marks E.second E.fourth D.disjoint_second_fourth hp (hr.subset hq)
    rcases h.1 with rfl | rfl
    · rcases h.2 with h | h
      · exact hbd h
      · exact hab (mem_singleton_iff.mp h).symm
    · rcases h.2 with h | h
      · exact hcd h
      · exact hac (mem_singleton_iff.mp h).symm
  have h := sew_four_arcs p q r s E.first.cut.injective E.second.cut.injective
    (E.fourth.cut.injective.comp unitInterval.symm_involutive.injective)
    (E.third.cut.injective.comp unitInterval.symm_involutive.injective) h₁₂ h₄₃ h₁₄ h₂₃ h₁₃ h₂₄
  rw [hr, hs, union_comm (range E.fourth.arc)] at h
  exact h

theorem PushedCycle.rim_subset_window {W T Ω Γ : Set ℂ} {D : FourSectorPaths W T Ω Γ}
    (E : PushedCycle D) : E.rim ⊆ W :=
  union_subset (union_subset E.first.inWindow E.second.inWindow)
    (union_subset E.third.inWindow E.fourth.inWindow)

/-- On the old rim union, the new Jordan rim contains only the four
marks. In particular its new open arcs miss every full outgoing arm. -/
theorem PushedCycle.rim_hits_old {W T Ω Γ : Set ℂ} {D : FourSectorPaths W T Ω Γ}
    (E : PushedCycle D) : E.rim ∩ Γ ⊆ marks D := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := D.open_sectors_avoid_rims
  rintro z ⟨(hz | hz) | hz | hz, hΓ⟩
  · rcases E.first.range_cases hz with h | rfl | rfl
    · exact (disjoint_left.mp h₁ h hΓ).elim
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rcases E.second.range_cases hz with h | rfl | rfl
    · exact (disjoint_left.mp h₂ h hΓ).elim
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · rcases E.third.range_cases hz with h | rfl | rfl
    · exact (disjoint_left.mp h₃ h hΓ).elim
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rcases E.fourth.range_cases hz with h | rfl | rfl
    · exact (disjoint_left.mp h₄ h hΓ).elim
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl rfl

end Bolza.G4AmbientJointDiskRimPushedCycle
