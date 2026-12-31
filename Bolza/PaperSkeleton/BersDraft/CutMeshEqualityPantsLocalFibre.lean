/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Separation.Regular

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsLocalFibre

open Set Function Topology

variable {A B : Type} [TopologicalSpace A] [CompactSpace A] [T2Space A]
variable [TopologicalSpace B] [T2Space B]

private theorem image_compl_cover {F : A → B} (hs : Surjective F) (U V : Set A)
    (hd : Disjoint U V) : F '' Uᶜ ∪ F '' Vᶜ = univ := by
  apply eq_univ_of_forall
  intro z
  obtain ⟨a, rfl⟩ := hs z
  by_cases ha : a ∈ U
  · exact Or.inr ⟨a, fun hb => disjoint_left.mp hd ha hb, rfl⟩
  · exact Or.inl ⟨a, ha, rfl⟩

private theorem ordinary_fibre_eq {F : A → B} {S : Set B}
    (hi : InjOn F (F ⁻¹' Sᶜ)) {a b : A} (ha : F a ∉ S) (he : F a = F b) : a = b := by
  have hb : F b ∉ S := by rwa [← he]
  exact hi ha hb he

private theorem off_set_no_overlap {F : A → B} {S : Set B}
    (hi : InjOn F (F ⁻¹' Sᶜ)) {U V : Set A} {W : Set B}
    (hW : F ⁻¹' W ⊆ U ∪ V) :
    (W \ S) ∩ (F '' Uᶜ ∩ F '' Vᶜ) = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro z ⟨⟨hz, hzS⟩, ⟨a, ha, haF⟩, ⟨b, hb, hbF⟩⟩
  have haS : F a ∉ S := by rwa [haF]
  have hEq : a = b := ordinary_fibre_eq hi haS (haF.trans hbF.symm)
  subst b
  have haW : F a ∈ W := by rwa [haF]
  rcases hW haW with h | h
  · exact ha h
  · exact hb h

private theorem off_set_has_image {F : A → B} (hF : Continuous F) {S : Set B}
    (hdense : Dense (F ⁻¹' Sᶜ)) {a : A} {W : Set B}
    (hW : IsOpen W) (haW : F a ∈ W) {O : Set A} (hO : IsOpen O) (haO : a ∈ O) :
    ∃ b ∈ O, F b ∈ W \ S := by
  have hop : IsOpen (O ∩ F ⁻¹' W) := hO.inter (hW.preimage hF)
  obtain ⟨b, hb, hbS⟩ := (dense_iff_inter_open.mp hdense) (O ∩ F ⁻¹' W) hop ⟨a, haO, haW⟩
  exact ⟨b, hb.1, hb.2, hbS⟩

/-- Distinct points in a finite exceptional fibre would separate the
nearby ordinary points. Preconnected deleted neighborhoods exclude this. -/
theorem injective_of_preconnected_deleted_neighborhoods {F : A → B} {S : Set B}
    (hF : Continuous F) (honto : Surjective F) (hfinite : ∀ z ∈ S, (F ⁻¹' {z}).Finite)
    (hinj : InjOn F (F ⁻¹' Sᶜ)) (hdense : Dense (F ⁻¹' Sᶜ))
    (hlocal : ∀ z ∈ S, ∀ N : Set B, IsOpen N → z ∈ N →
      ∃ W : Set B, IsOpen W ∧ z ∈ W ∧ W ⊆ N ∧ IsPreconnected (W \ S)) :
    Injective F := by
  intro a b he
  by_cases hz : F a ∈ S
  · by_contra hne
    let G : Set A := F ⁻¹' {F a} \ {a}
    have hG : G.Finite := (hfinite (F a) hz).subset (fun _ h => h.1)
    have hdG : Disjoint ({a} : Set A) G := by
      apply disjoint_left.mpr
      rintro p hp hpG
      exact hpG.2 hp
    obtain ⟨U, V, hU, hV, hUa, hVG, hUV⟩ :=
      normal_separation (isClosed_singleton (x := a)) hG.isClosed hdG
    have haU : a ∈ U := hUa (mem_singleton a)
    have hbV : b ∈ V := hVG ⟨mem_singleton_iff.mpr he.symm,
      fun hb => hne (mem_singleton_iff.mp hb).symm⟩
    let N := (F '' (U ∪ V)ᶜ)ᶜ
    have hN : IsOpen N := (hF.isClosedMap _ (hU.union hV).isClosed_compl).isOpen_compl
    have hzN : F a ∈ N := by
      rintro ⟨p, hp, hpF⟩
      by_cases hpa : p = a
      · exact hp (Or.inl (hpa.symm ▸ haU))
      · exact hp (Or.inr (hVG ⟨mem_singleton_iff.mpr hpF, hpa⟩))
    obtain ⟨W, hW, hzW, hWN, hpre⟩ := hlocal (F a) hz N hN hzN
    have hsub : F ⁻¹' W ⊆ U ∪ V := by
      intro p hp
      by_contra hp'
      exact (hWN hp) ⟨p, hp', rfl⟩
    have hcover : W \ S ⊆ F '' Uᶜ ∪ F '' Vᶜ := by
      rw [image_compl_cover honto U V hUV]
      exact subset_univ _
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hpre _ _
        (hF.isClosedMap _ hU.isClosed_compl) (hF.isClosedMap _ hV.isClosed_compl)
        hcover (off_set_no_overlap hinj hsub) with hleft | hright
    · obtain ⟨p, hp, hpF⟩ := off_set_has_image hF hdense hW hzW hU haU
      obtain ⟨q, hq, hqp⟩ := hleft hpF
      exact hq (ordinary_fibre_eq hinj hpF.2 hqp.symm ▸ hp)
    · have hbW : F b ∈ W := he ▸ hzW
      obtain ⟨p, hp, hpF⟩ := off_set_has_image hF hdense hW hbW hV hbV
      obtain ⟨q, hq, hqp⟩ := hright hpF
      exact hq (ordinary_fibre_eq hinj hpF.2 hqp.symm ▸ hp)
  · exact ordinary_fibre_eq hinj hz he

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsLocalFibre
