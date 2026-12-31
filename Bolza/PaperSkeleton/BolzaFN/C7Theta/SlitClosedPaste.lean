/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Data.Fintype.Basic

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitClosedPaste

open Set Topology

variable {I X : Type*} [TopologicalSpace X]
variable {A B : Set X} {P Q : I → Set X}

private def pasteMap (cover : ∀ x : A, ∃ i, x.val ∈ P i)
    (sub : ∀ i, Q i ⊆ B) (H : ∀ i, P i ≃ₜ Q i) : A → B :=
  fun x => ⟨(H (cover x).choose ⟨x.val, (cover x).choose_spec⟩).val,
    sub _ (H (cover x).choose ⟨x.val, (cover x).choose_spec⟩).property⟩

private theorem pasteMap_eq (cover : ∀ x : A, ∃ i, x.val ∈ P i)
    (sub : ∀ i, Q i ⊆ B) (H : ∀ i, P i ≃ₜ Q i)
    (agree : ∀ i j x (hi : x ∈ P i) (hj : x ∈ P j),
      (H i ⟨x, hi⟩).val = (H j ⟨x, hj⟩).val)
    (i : I) (x : A) (hx : x.val ∈ P i) :
    (pasteMap cover sub H x).val = (H i ⟨x.val, hx⟩).val :=
  agree (cover x).choose i x.val (cover x).choose_spec hx

private theorem continuous_finset_closed {Y : Type*} [TopologicalSpace Y]
    {f : X → Y} {U : I → Set X} (hU : ∀ i, IsClosed (U i))
    (hf : ∀ i, ContinuousOn f (U i)) (t : Finset I) :
    IsClosed (⋃ i ∈ t, U i) ∧ ContinuousOn f (⋃ i ∈ t, U i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have he : (⋃ j ∈ insert i t, U j) = U i ∪ ⋃ j ∈ t, U j := by
      ext x
      simp only [Finset.mem_insert, mem_iUnion, mem_union]
      constructor
      · rintro ⟨j, hj | hj, hx⟩
        · exact Or.inl (hj ▸ hx)
        · exact Or.inr ⟨j, hj, hx⟩
      · rintro (hx | ⟨j, hj, hx⟩)
        · exact ⟨i, Or.inl rfl, hx⟩
        · exact ⟨j, Or.inr hj, hx⟩
    rw [he]
    exact ⟨(hU i).union ih.1, (hf i).union_of_isClosed ih.2 (hU i) ih.1⟩

private theorem pasteMap_continuous [Fintype I] (cover : ∀ x : A, ∃ i, x.val ∈ P i)
    (sub : ∀ i, Q i ⊆ B) (H : ∀ i, P i ≃ₜ Q i) (hP : ∀ i, IsClosed (P i))
    (agree : ∀ i j x (hi : x ∈ P i) (hj : x ∈ P j),
      (H i ⟨x, hi⟩).val = (H j ⟨x, hj⟩).val) :
    Continuous (pasteMap cover sub H) := by
  let U (i : I) : Set A := Subtype.val ⁻¹' P i
  have hU (i : I) : IsClosed (U i) := (hP i).preimage continuous_subtypeVal
  have hc (i : I) : ContinuousOn (pasteMap cover sub H) (U i) := by
    apply continuousOn_iff_continuous_restrict.mpr
    let inc (x : U i) : P i := ⟨x.val.val, x.property⟩
    have hi : Continuous inc :=
      (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
    let out (y : Q i) : B := ⟨y.val, sub i y.property⟩
    have ho : Continuous out := continuous_subtypeVal.subtype_mk _
    refine (ho.comp ((H i).continuous.comp hi)).congr ?_
    intro x
    exact (Subtype.ext (pasteMap_eq cover sub H agree i x.val x.property)).symm
  have he : (⋃ i ∈ (Finset.univ : Finset I), U i) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := cover x
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Finset.mem_univ i, hi⟩⟩
  simpa only [he, continuousOn_univ] using
    (continuous_finset_closed hU hc (Finset.univ : Finset I)).2

private theorem pasteMap_left_inverse (coverA : ∀ x : A, ∃ i, x.val ∈ P i)
    (coverB : ∀ y : B, ∃ i, y.val ∈ Q i) (subA : ∀ i, P i ⊆ A) (subB : ∀ i, Q i ⊆ B)
    (H : ∀ i, P i ≃ₜ Q i)
    (agreeA : ∀ i j x (hi : x ∈ P i) (hj : x ∈ P j),
      (H i ⟨x, hi⟩).val = (H j ⟨x, hj⟩).val)
    (agreeB : ∀ i j x (hi : x ∈ Q i) (hj : x ∈ Q j),
      ((H i).symm ⟨x, hi⟩).val = ((H j).symm ⟨x, hj⟩).val) :
    Function.LeftInverse (pasteMap coverB subA (fun i => (H i).symm)) (pasteMap coverA subB H) := by
  intro x
  obtain ⟨i, hi⟩ := coverA x
  let y := pasteMap coverA subB H x
  have hy := pasteMap_eq coverA subB H agreeA i x hi
  have hyi : y.val ∈ Q i := hy.symm ▸ (H i ⟨x.val, hi⟩).property
  have he : (⟨y.val, hyi⟩ : Q i) = H i ⟨x.val, hi⟩ := Subtype.ext hy
  apply Subtype.ext
  exact (pasteMap_eq coverB subA (fun j => (H j).symm) agreeB i y hyi).trans
    (congrArg Subtype.val ((congrArg (H i).symm he).trans ((H i).symm_apply_apply _)))

/-- Paste compatible homeomorphisms and their inverses on finite closed covers. -/
def pasteHomeomorph [Fintype I] (coverA : ∀ x : A, ∃ i, x.val ∈ P i)
    (coverB : ∀ y : B, ∃ i, y.val ∈ Q i) (subA : ∀ i, P i ⊆ A) (subB : ∀ i, Q i ⊆ B)
    (H : ∀ i, P i ≃ₜ Q i) (closedA : ∀ i, IsClosed (P i)) (closedB : ∀ i, IsClosed (Q i))
    (agreeA : ∀ i j x (hi : x ∈ P i) (hj : x ∈ P j),
      (H i ⟨x, hi⟩).val = (H j ⟨x, hj⟩).val)
    (agreeB : ∀ i j x (hi : x ∈ Q i) (hj : x ∈ Q j),
      ((H i).symm ⟨x, hi⟩).val = ((H j).symm ⟨x, hj⟩).val) : A ≃ₜ B where
  toFun := pasteMap coverA subB H
  invFun := pasteMap coverB subA (fun i => (H i).symm)
  left_inv := pasteMap_left_inverse coverA coverB subA subB H agreeA agreeB
  right_inv := pasteMap_left_inverse coverB coverA subB subA (fun i => (H i).symm) agreeB agreeA
  continuous_toFun := pasteMap_continuous coverA subB H closedA agreeA
  continuous_invFun := pasteMap_continuous coverB subA (fun i => (H i).symm) closedB agreeB

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitClosedPaste
