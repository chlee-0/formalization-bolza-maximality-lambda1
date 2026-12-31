/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientJointDiskRimPushedCycle
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskRimBandPieces

open Set TauCeti
open G4AmbientJointDiskRimCollaredCell (CollaredCell)
open G4AmbientJointDiskRimCyclicSplices (FourSectorPaths)
open G4AmbientJointDiskRimPushedCycle (PushedCycle)
open G4AmbientJointDiskRimSpliceCells (SectorPath)
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain (inside)

/-- The set data of a collar cut, used for the finite union of the
inner and outer pieces. -/
structure Piece (W T : Set ℂ) where
  sector : Set ℂ
  oldArc : Set ℂ
  newArc : Set ℂ
  outerBank : Set ℂ
  jordan : IsJordanCurve sector
  innerJordan : IsJordanCurve (newArc ∪ oldArc)
  outerJordan : IsJordanCurve (newArc ∪ outerBank)
  trace : T ∩ filledHull sector = oldArc
  oldInWindow : oldArc ⊆ W
  oldOnRim : oldArc ⊆ sector
  cover : filledHull (newArc ∪ oldArc) ∪ filledHull (newArc ∪ outerBank) = filledHull sector
  meet : filledHull (newArc ∪ oldArc) ∩ filledHull (newArc ∪ outerBank) = newArc
  innerTrace : filledHull (newArc ∪ oldArc) ∩ sector = oldArc
  outerTrace : filledHull (newArc ∪ outerBank) ∩ oldArc ⊆ newArc

abbrev Piece.hull {W T : Set ℂ} (P : Piece W T) := filledHull P.sector
abbrev Piece.inner {W T : Set ℂ} (P : Piece W T) := filledHull (P.newArc ∪ P.oldArc)
abbrev Piece.outerRim {W T : Set ℂ} (P : Piece W T) := P.newArc ∪ P.outerBank
abbrev Piece.outer {W T : Set ℂ} (P : Piece W T) := filledHull P.outerRim

def pieces {W T Ω Γ : Set ℂ} {D : FourSectorPaths W T Ω Γ}
    (E : PushedCycle D) (i : Fin 4) : Piece W T :=
  let ofCell {a b : ℂ} {S : SectorPath W T a b} (F : CollaredCell S) : Piece W T :=
    ⟨S.rim, range S.arc, range F.arc, range F.outerBank, S.jordan, F.innerJordan,
      F.outerJordan, S.trace, S.inWindow, S.onRim, F.cover, F.meet, F.innerTrace, F.outerTrace⟩
  match i.val with
  | 0 => ofCell E.first
  | 1 => ofCell E.second
  | 2 => ofCell E.third
  | _ => ofCell E.fourth

private theorem union_four (S : Fin 4 → Set ℂ) :
    (⋃ i, S i) = (S 0 ∪ S 1) ∪ (S 2 ∪ S 3) := by
  refine Subset.antisymm ?_ ?_
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  · rintro z (hz | hz)
    · rcases hz with h | h
      · exact mem_iUnion.mpr ⟨0, h⟩
      · exact mem_iUnion.mpr ⟨1, h⟩
    · rcases hz with h | h
      · exact mem_iUnion.mpr ⟨2, h⟩
      · exact mem_iUnion.mpr ⟨3, h⟩

/-- The indexed pieces preserve the cover and pairwise separation of
the four sectors and the exact range of the sewn boundary. -/
theorem pieces_geometry {W T Ω Γ : Set ℂ} {D : FourSectorPaths W T Ω Γ}
    (E : PushedCycle D) :
    (⋃ i, (pieces E i).hull) = Ω ∧ (⋃ i, (pieces E i).newArc) = E.rim ∧
      (∀ i j, i ≠ j → Disjoint (inside (pieces E i).sector) (inside (pieces E j).sector)) ∧
      ∀ i, Disjoint (inside (pieces E i).sector) Γ := by
  refine ⟨(union_four (fun i => (pieces E i).hull)).trans D.cover,
    (union_four (fun i => (pieces E i).newArc)).trans rfl, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      first
      | exact (h rfl).elim
      | exact D.disjoint_first_second
      | exact D.disjoint_first_second.symm
      | exact D.disjoint_first_third
      | exact D.disjoint_first_third.symm
      | exact D.disjoint_first_fourth
      | exact D.disjoint_first_fourth.symm
      | exact D.disjoint_second_third
      | exact D.disjoint_second_third.symm
      | exact D.disjoint_second_fourth
      | exact D.disjoint_second_fourth.symm
      | exact D.disjoint_third_fourth
      | exact D.disjoint_third_fourth.symm
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := D.open_sectors_avoid_rims
    intro i
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄

theorem piece_rim_subset {W T Ω Γ : Set ℂ} {D : FourSectorPaths W T Ω Γ}
    (E : PushedCycle D) (i : Fin 4) : (pieces E i).sector ⊆ Γ := by
  refine Subset.trans ?_ D.rim_cover.subset
  fin_cases i
  · exact subset_union_left.trans subset_union_left
  · exact subset_union_right.trans subset_union_left
  · exact subset_union_left.trans subset_union_right
  · exact subset_union_right.trans subset_union_right

end Bolza.G4AmbientJointDiskRimBandPieces
