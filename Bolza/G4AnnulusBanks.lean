/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusRadial
public import Mathlib.Topology.Path
import Mathlib.Topology.Connected.Clopen

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusBanks

open Set Bolza.PaperSkeleton.Model

private def bankCoordinate {X : Surface} {A : Set X.carrier} {x : X.carrier}
    (E : unitInterval × UnitAddCircle ≃ₜ A) (p : Path x x) (hp : range p ⊆ A)
    (t : unitInterval) : unitInterval :=
  (E.symm ⟨p t, hp (mem_range_self t)⟩).1

private theorem stays_on_one_bank {X : Surface} {A : Set X.carrier} {x : X.carrier}
    (E : unitInterval × UnitAddCircle ≃ₜ A) (p : Path x x) (hp : range p ⊆ A)
    (hA : IsClosed A) (hfront : range p ⊆ frontier A) :
    (∀ t, bankCoordinate (X := X) E p hp t = 0) ∨
      (∀ t, bankCoordinate (X := X) E p hp t = 1) := by
  have hc : Continuous (bankCoordinate (X := X) E p hp) :=
    (E.symm.continuous.comp (p.continuous.subtype_mk _)).fst
  have hsub : range (bankCoordinate (X := X) E p hp) ⊆ ({0} : Set unitInterval) ∪ {1} := by
    rintro _ ⟨t, rfl⟩
    exact (G4AnnulusRadial.mem_frontier_iff_on_bank (X := X) hA E ⟨p t, hp (mem_range_self t)⟩).mp
      (hfront (mem_range_self t))
  have hd : ({0} : Set unitInterval) ∩ {1} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro r hr
    exact zero_ne_one ((mem_singleton_iff.mp hr.1).symm.trans (mem_singleton_iff.mp hr.2))
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp (isPreconnected_range hc) _ _
      isClosed_singleton isClosed_singleton hsub (by rw [hd, inter_empty]) with h | h
  · exact Or.inl (fun t => mem_singleton_iff.mp (h (mem_range_self t)))
  · exact Or.inr (fun t => mem_singleton_iff.mp (h (mem_range_self t)))

private theorem bank_met {X : Surface} {A : Set X.carrier} {x y : X.carrier}
    (E : unitInterval × UnitAddCircle ≃ₜ A) (p : Path x x) (q : Path y y)
    (hp : range p ⊆ A) (hq : range q ⊆ A) (hA : IsClosed A)
    (hfront : frontier A = range p ∪ range q)
    (r : unitInterval) (hr : r = 0 ∨ r = 1) :
    (∃ t, bankCoordinate (X := X) E p hp t = r) ∨
      (∃ t, bankCoordinate (X := X) E q hq t = r) := by
  let z := E (r, 0)
  have hz : z.val ∈ frontier A :=
    (G4AnnulusRadial.mem_frontier_iff_on_bank (X := X) hA E z).mpr
      (by simpa only [z, E.symm_apply_apply] using hr)
  rw [hfront] at hz
  rcases hz with ⟨t, ht⟩ | ⟨t, ht⟩
  · have he : (⟨p t, hp (mem_range_self t)⟩ : A) = z := Subtype.ext ht
    refine Or.inl ⟨t, ?_⟩
    change (E.symm (⟨p t, hp (mem_range_self t)⟩ : A)).1 = r
    rw [he]
    exact congrArg Prod.fst (E.symm_apply_apply (r, 0))
  · have he : (⟨q t, hq (mem_range_self t)⟩ : A) = z := Subtype.ext ht
    refine Or.inr ⟨t, ?_⟩
    change (E.symm (⟨q t, hq (mem_range_self t)⟩ : A)).1 = r
    rw [he]
    exact congrArg Prod.fst (E.symm_apply_apply (r, 0))

private def reverseInterval : unitInterval ≃ₜ unitInterval where
  toFun := unitInterval.symm
  invFun := unitInterval.symm
  left_inv := unitInterval.symm_symm
  right_inv := unitInterval.symm_symm
  continuous_toFun := unitInterval.continuous_symm
  continuous_invFun := unitInterval.continuous_symm

/-- Mark an unlabelled annulus chart by the two specified frontier paths. -/
theorem exists_labelled_annulus {X : Surface} {A : Set X.carrier} {x y : X.carrier}
    (p : Path x x) (q : Path y y) (hA : IsClosed A)
    (hfront : frontier A = range p ∪ range q) (E : unitInterval × UnitAddCircle ≃ₜ A) :
    ∃ (F : unitInterval × UnitAddCircle ≃ₜ A) (hp : range p ⊆ A) (hq : range q ⊆ A),
      (∀ t : unitInterval, (F.symm ⟨p t, hp (mem_range_self t)⟩).1 = 0) ∧
      (∀ t : unitInterval, (F.symm ⟨q t, hq (mem_range_self t)⟩).1 = 1) := by
  have hpF : range p ⊆ frontier A := by rw [hfront]; exact subset_union_left
  have hqF : range q ⊆ frontier A := by rw [hfront]; exact subset_union_right
  have hsub : frontier A ⊆ A := frontier_subset_closure.trans hA.closure_eq.subset
  have hp := hpF.trans hsub
  have hq := hqF.trans hsub
  rcases stays_on_one_bank (X := X) E p hp hA hpF with h₀ | h₁ <;>
    rcases stays_on_one_bank (X := X) E q hq hA hqF with k₀ | k₁
  · rcases bank_met (X := X) E p q hp hq hA hfront 1 (Or.inr rfl) with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact (zero_ne_one ((h₀ t).symm.trans ht)).elim
    · exact (zero_ne_one ((k₀ t).symm.trans ht)).elim
  · exact ⟨E, hp, hq, h₀, k₁⟩
  · let F := (reverseInterval.prodCongr (Homeomorph.refl UnitAddCircle)).trans E
    refine ⟨F, hp, hq, fun t => ?_, fun t => ?_⟩
    · change unitInterval.symm (bankCoordinate (X := X) E p hp t) = 0
      rw [h₁, unitInterval.symm_one]
    · change unitInterval.symm (bankCoordinate (X := X) E q hq t) = 1
      rw [k₀, unitInterval.symm_zero]
  · rcases bank_met (X := X) E p q hp hq hA hfront 0 (Or.inl rfl) with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact (one_ne_zero ((h₁ t).symm.trans ht)).elim
    · exact (one_ne_zero ((k₁ t).symm.trans ht)).elim

end Bolza.G4AnnulusBanks
