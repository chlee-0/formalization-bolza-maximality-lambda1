/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalClosedPatchPasting
public import Bolza.CutMeshPlanarNormalLevelWindow
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusMarkedWindowPasting

open Set
open CutMeshPlanarNormalClosedPatchPasting CutMeshPlanarNormalLevelWindow

def quarterLeft : unitInterval := windowParameter ⟨1 / 4, le_rfl, by norm_num⟩
def quarterRight : unitInterval := windowParameter ⟨3 / 4, by norm_num, le_rfl⟩

theorem quarterLeft_lt_quarterRight : quarterLeft < quarterRight := by
  change (1 / 4 : ℝ) < 3 / 4
  norm_num

private def pieces : Option Bool → Set unitInterval
  | none => Icc quarterLeft quarterRight
  | some false => Iic quarterLeft
  | some true => Ici quarterRight

private theorem pieces_cover : (⋃ i, pieces i) = univ := by
  apply eq_univ_of_forall
  intro t
  rcases le_or_gt t quarterLeft with h | h
  · exact mem_iUnion.mpr ⟨some false, h⟩
  rcases le_or_gt quarterRight t with h' | h'
  · exact mem_iUnion.mpr ⟨some true, h'⟩
  · exact mem_iUnion.mpr ⟨none, h.le, h'.le⟩

private def middleParameter (t : pieces none) : QuarterWindow :=
  ⟨t.val.val, t.property.1, t.property.2⟩

variable {S : Type} [TopologicalSpace S]

/-- Paste the two closed tails to the marked middle side at the
two window parameters. Each branch keeps its original parameter. -/
theorem exists_paste_marked_window
    (left : Iic quarterLeft → S) (mid : QuarterWindow → S) (right : Ici quarterRight → S)
    (hl : Continuous left) (hm : Continuous mid) (hr : Continuous right)
    (hleft : left ⟨quarterLeft, le_rfl⟩ = mid ⟨1 / 4, le_rfl, by norm_num⟩)
    (hright : right ⟨quarterRight, le_rfl⟩ = mid ⟨3 / 4, by norm_num, le_rfl⟩) :
    ∃ a : unitInterval → S, Continuous a ∧
      (∀ t : Iic quarterLeft, a t.val = left t) ∧
      (∀ t : QuarterWindow, a (windowParameter t) = mid t) ∧
      (∀ t : Ici quarterRight, a t.val = right t) := by
  let f : ∀ i, pieces i → S
    | none => mid ∘ middleParameter
    | some false => left
    | some true => right
  have hclosed : ∀ i, IsClosed (pieces i)
    | none => isClosed_Icc
    | some false => isClosed_Iic
    | some true => isClosed_Ici
  have hf : ∀ i, Continuous (f i)
    | none => hm.comp ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)
    | some false => hl
    | some true => hr
  have hL (t : unitInterval) (ht : t ∈ pieces none) (ht' : t ∈ pieces (some false)) :
      f (some false) ⟨t, ht'⟩ = f none ⟨t, ht⟩ := by
    have he : t = quarterLeft := le_antisymm ht' ht.1
    subst t
    exact hleft
  have hR (t : unitInterval) (ht : t ∈ pieces none) (ht' : t ∈ pieces (some true)) :
      f (some true) ⟨t, ht'⟩ = f none ⟨t, ht⟩ := by
    have he : t = quarterRight := le_antisymm ht.2 ht'
    subst t
    exact hright
  have hsep (t : unitInterval) (hl' : t ∈ pieces (some false))
      (hr' : t ∈ pieces (some true)) : False :=
    quarterLeft_lt_quarterRight.not_ge
      ((show quarterRight ≤ t from hr').trans (show t ≤ quarterLeft from hl'))
  have hagree : ∀ i j (t : unitInterval) (hi : t ∈ pieces i) (hj : t ∈ pieces j),
      f i ⟨t, hi⟩ = f j ⟨t, hj⟩
    | none, none, _, _, _ => rfl
    | none, some false, t, hi, hj => (hL t hi hj).symm
    | none, some true, t, hi, hj => (hR t hi hj).symm
    | some false, none, t, hi, hj => hL t hj hi
    | some false, some false, _, _, _ => rfl
    | some false, some true, t, hi, hj => (hsep t hi hj).elim
    | some true, none, t, hi, hj => hR t hj hi
    | some true, some false, t, hi, hj => (hsep t hj hi).elim
    | some true, some true, _, _, _ => rfl
  obtain ⟨g, hg, h⟩ := exists_closed_patch_paste pieces hclosed f hf hagree
  let k (t : unitInterval) : (⋃ i, pieces i) := ⟨t, by rw [pieces_cover]; exact mem_univ t⟩
  refine ⟨g ∘ k, hg.comp (continuous_id.subtype_mk _), fun t => h (some false) t,
    ?_, fun t => h (some true) t⟩
  intro t
  exact h none ⟨windowParameter t, t.property⟩

end Bolza.G4AnnulusMarkedWindowPasting
