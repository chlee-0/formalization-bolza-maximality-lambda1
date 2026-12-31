/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalChamberAttachArc

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalBandAttachmentFibres

open Metric
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (leftPoint rightPoint)
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalChamberAttachArc
open CutMeshPlanarNormalBandDepth CutMeshPlanarNormalBandHalfPatches
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalSphereCapInversion

variable {ι : Type} {p q : ι → ℂ} {r : ι → ℝ}
variable (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
variable (hF : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1)

/-- A point on the depth-one side of a source half-band. -/
def bandMiddleSource (i : ι) (b : Bool) (t : LevelInterval (r i)) : BandAttachment F :=
  rightPoint _ _ ⟨i, b, t, 1⟩

theorem attachedBand_middle_image (i : ι) (b : Bool) (t : LevelInterval (r i)) :
    attachedBandMap F hF (bandMiddleSource F i b t) =
      includeComplex (F i (t, bandMiddle)).val := by
  change includeComplex (F i (t, bandDepth b 1)).val = _
  rw [bandDepth_one]

theorem bandMiddleSource_ne_other (i : ι) (b : Bool) (t : LevelInterval (r i)) :
    bandMiddleSource F i b t ≠ bandMiddleSource F i (!b) t := by
  intro h
  have hn : (1 : unitInterval) ≠ 0 := fun he =>
    one_ne_zero (congrArg (fun x : unitInterval => x.val) he)
  have he := bandAttachment_off_outer_injective F
    (⟨i, b, t, 1⟩ : BandPatches r) (⟨i, !b, t, 1⟩ : BandPatches r) hn hn h
  have hb : b = !b := congrArg (fun x : BandPatches r => x.2.1) he
  cases b <;> cases hb

private theorem attachedBand_right_fibre
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (x y : BandPatches r)
    (h : attachedBandMap F hF (rightPoint _ _ x) = attachedBandMap F hF (rightPoint _ _ y)) :
    x = y ∨ ∃ (i : ι) (t : LevelInterval (r i)) (b : Bool),
      x = ⟨i, b, t, 1⟩ ∧ y = ⟨i, !b, t, 1⟩ := by
  obtain ⟨i, b, t, u⟩ := x
  obtain ⟨j, c, s, v⟩ := y
  by_cases hij : i = j
  · subst j
    obtain ⟨hlevel, hdepth⟩ := (attachedBand_same_fibre F hF i b c (t, u) (s, v)).mp h
    change t = s at hlevel
    subst s
    rcases hdepth with ⟨rfl, hdepth⟩ | ⟨hu, hv⟩
    · change u = v at hdepth
      subst v
      exact Or.inl rfl
    · change u = 1 at hu
      change v = 1 at hv
      subst u
      subst v
      cases b <;> cases c
      · exact Or.inl rfl
      · exact Or.inr ⟨i, t, false, rfl, rfl⟩
      · exact Or.inr ⟨i, t, true, rfl, rfl⟩
      · exact Or.inl rfl
  · exact (attachedBand_distinct_fibres F hF hd ⟨i, b, t, u⟩ ⟨j, c, s, v⟩ hij h).elim

/-- After the depth-zero attachments, the only nontrivial fibres are the
two source copies at the same level on a band's depth-one side. -/
theorem attachedBandMap_fibre
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (x y : BandAttachment F) :
    attachedBandMap F hF x = attachedBandMap F hF y ↔ x = y ∨
      ∃ (i : ι) (t : LevelInterval (r i)) (b : Bool),
        x = bandMiddleSource F i b t ∧ y = bandMiddleSource F i (!b) t := by
  constructor
  · intro h
    obtain ⟨x, rfl⟩ := Quot.exists_rep x
    obtain ⟨y, rfl⟩ := Quot.exists_rep y
    cases x with
    | inl x =>
        exact Or.inl (((attachedBand_back_exact F hF (Quot.mk _ y) x).mp h.symm).symm)
    | inr x =>
        cases y with
        | inl y =>
            exact Or.inl ((attachedBand_back_exact F hF (rightPoint _ _ x) y).mp h)
        | inr y =>
            rcases attachedBand_right_fibre F hF hd x y h with rfl | ⟨i, t, b, rfl, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨i, t, b, rfl, rfl⟩
  · rintro (rfl | ⟨i, t, b, rfl, rfl⟩)
    · rfl
    · exact (attachedBand_middle_image F hF i b t).trans
        (attachedBand_middle_image F hF i (!b) t).symm

end Bolza.CutMeshPlanarNormalBandAttachmentFibres
