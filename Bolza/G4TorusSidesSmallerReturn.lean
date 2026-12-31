/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesReturnExit
public import Mathlib.Data.Set.Card
import Bolza.G4TorusSidesReturnCorners
import all Bolza.PaperSkeleton.Straightening.AnnulusCrosscutOrder

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesSmallerReturn

open Set Topology TauCeti
open G4TorusSidesReturnRegion G4TorusSidesReturnExit G4TorusSidesReturnCorners
open PaperSkeleton.Straightening.AnnulusCrosscutOrder (filledHull_mono_jordan)

variable {ι κ : Type*} {L : ι → C(ℝ, ℂ)} {M : κ → C(ℝ, ℂ)}

/-- The full trace of a family of lifted lines in the planar development. -/
def trace {σ : Type*} (F : σ → C(ℝ, ℂ)) : Set ℂ := ⋃ i, range (F i)

private theorem new_bank_meets_only_at_ends (D : ReturnRegion L M)
    (hiL : ∀ i, Function.Injective (L i)) (hiM : ∀ j, Function.Injective (M j))
    {k : ι} {s t : ℝ}
    (hs : L k s ∈ M D.j '' uIcc D.u D.v)
    (ht : L k t ∈ M D.j '' uIcc D.u D.v)
    (hgap : ∀ r ∈ Ioo s t, L k r ∈ interior D.region) (hst : s < t) :
    L k '' Icc s t ∩ M D.j '' uIcc D.u D.v = {L k s, L k t} := by
  have hfront := (D.region_properties hiL hiM).2.1
  ext x
  constructor
  · rintro ⟨⟨r, hr, rfl⟩, hx⟩
    by_cases he : r = s
    · exact Or.inl (congrArg (L k) he)
    by_cases he' : r = t
    · exact Or.inr (congrArg (L k) he')
    have hf := hfront.symm.subset (show L k r ∈ D.rim from Or.inr hx)
    exact (hf.2 (hgap r ⟨lt_of_le_of_ne hr.1 (Ne.symm he), lt_of_le_of_ne hr.2 he'⟩)).elim
  · rintro (hs' | ht')
    · have hs' : x = L k s := hs'
      exact ⟨⟨s, ⟨le_rfl, hst.le⟩, hs'.symm⟩, hs'.symm ▸ hs⟩
    · have ht' : x = L k t := ht'
      exact ⟨⟨t, ⟨hst.le, le_rfl⟩, ht'.symm⟩, ht'.symm ▸ ht⟩

/-- A visit by a first-family line to the interior cuts off a smaller
return region. At least one old contact is lost in the cut. -/
theorem exists_smaller_return (D : ReturnRegion L M)
    (hiL : ∀ i, Function.Injective (L i)) (hiM : ∀ j, Function.Injective (M j))
    (hpair : ∀ i k, range (L i) = range (L k) ∨ Disjoint (range (L i)) (range (L k)))
    (hproper : ∀ i (A : Set ℂ), IsCompact A → IsCompact (L i ⁻¹' A))
    {i : ι} {w : ℝ} (hw : L i w ∈ interior D.region) :
    ∃ E : ReturnRegion L M, E.region ⊆ D.region ∧
      (E.region ∩ (trace L ∩ trace M)) ⊂ (D.region ∩ (trace L ∩ trace M)) := by
  obtain ⟨hA, hfront, _⟩ := D.region_properties hiL hiM
  obtain ⟨k, a, b, hab, hk, ha, hb, hgap⟩ :=
    exists_return_to_other_bank D hiL hiM hpair hproper hw
  have hmeet := new_bank_meets_only_at_ends D hiL hiM ha hb hgap hab
  obtain ⟨u, hu, hu'⟩ := ha
  obtain ⟨v, hv, hv'⟩ := hb
  have hshort : M D.j '' uIcc u v ⊆ M D.j '' uIcc D.u D.v :=
    image_mono (uIcc_subset_uIcc hu hv)
  have hshortmeet : L k '' uIcc a b ∩ M D.j '' uIcc u v = {L k a, L k b} := by
    rw [uIcc_of_le hab.le]
    refine Subset.antisymm ((inter_subset_inter subset_rfl hshort).trans hmeet.subset) ?_
    rintro x (h | h)
    · have h : x = L k a := h
      exact ⟨⟨a, ⟨le_rfl, hab.le⟩, h.symm⟩, ⟨u, left_mem_uIcc, hu'.trans h.symm⟩⟩
    · have h : x = L k b := h
      exact ⟨⟨b, ⟨hab.le, le_rfl⟩, h.symm⟩, ⟨v, right_mem_uIcc, hv'.trans h.symm⟩⟩
  let E : ReturnRegion L M := ⟨k, D.j, a, b, u, v, hab.ne, hu'.symm, hv'.symm, hshortmeet⟩
  have hspan : L k '' uIcc a b ⊆ D.region := by
    rw [uIcc_of_le hab.le, ← closure_Ioo hab.ne]
    exact (image_closure_subset_closure_image (L k).continuous).trans
      (closure_minimal (fun _ ⟨r, hr, hr'⟩ => hr' ▸ interior_subset (hgap r hr)) hA.isClosed)
  have hβ : M D.j '' uIcc u v ⊆ D.rim := hshort.trans subset_union_right
  have hsub : E.region ⊆ D.region :=
    filledHull_mono_jordan (D.jordan hiL hiM)
      (union_subset hspan (hβ.trans subset_filledHull))
  have hex := old_corner_outside_shortened_bank D hiL hiM hk hab hu hv hu'.symm hv'.symm hgap
  have hcorner (x : ℂ) (hx : x ∈ ({L D.i D.s, L D.i D.t} : Set ℂ))
      (hmiss : x ∉ M D.j '' uIcc u v) :
      x ∈ D.region ∩ (trace L ∩ trace M) ∧ x ∉ E.region := by
    have hxm := D.meet.symm.subset hx
    have hxr : x ∈ D.rim := Or.inl hxm.1
    refine ⟨⟨subset_filledHull hxr, ?_, ?_⟩, ?_⟩
    · exact mem_iUnion.mpr ⟨D.i, image_subset_range _ _ hxm.1⟩
    · exact mem_iUnion.mpr ⟨D.j, image_subset_range _ _ hxm.2⟩
    · intro hxE
      have hxi : x ∉ interior E.region := fun h =>
        (hfront.symm.subset hxr).2 (interior_mono hsub h)
      have hxf : x ∈ frontier E.region := ⟨subset_closure hxE, hxi⟩
      rcases (E.region_properties hiL hiM).2.1.subset hxf with hp | hm
      · have hp' : x ∈ L k '' uIcc a b := hp
        rw [uIcc_of_le hab.le] at hp'
        have he := hmeet.subset ⟨hp', hxm.2⟩
        rcases he with he | he
        · have he : x = L k a := he
          exact hmiss ⟨u, left_mem_uIcc, hu'.trans he.symm⟩
        · have he : x = L k b := he
          exact hmiss ⟨v, right_mem_uIcc, hv'.trans he.symm⟩
      · exact hmiss hm
  obtain ⟨x, hx, hmiss⟩ : ∃ x, x ∈ ({L D.i D.s, L D.i D.t} : Set ℂ) ∧
      x ∉ M D.j '' uIcc u v := by
    by_cases hs : L D.i D.s ∈ M D.j '' uIcc u v
    · exact ⟨L D.i D.t, Or.inr (mem_singleton _), fun ht => hex ⟨hs, ht⟩⟩
    · exact ⟨L D.i D.s, Or.inl rfl, hs⟩
  refine ⟨E, hsub, ?_⟩
  rw [ssubset_def]
  exact ⟨inter_subset_inter hsub subset_rfl,
    fun h => (hcorner x hx hmiss).2 (h (hcorner x hx hmiss).1).1⟩

end Bolza.G4TorusSidesSmallerReturn
