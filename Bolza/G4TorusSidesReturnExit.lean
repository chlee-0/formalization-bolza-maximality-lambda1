/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesReturnRegion
import Bolza.G4TorusSidesCompactReturnBracket

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesReturnExit

open Set Topology TauCeti
open G4TorusSidesReturnRegion
open G4TorusSidesCompactReturnBracket (exists_frontier_return)

variable {ι κ : Type*} {L : ι → C(ℝ, ℂ)} {M : κ → C(ℝ, ℂ)}

private theorem no_span_exit_at_interior_parameter (F : ℝ → ℂ) {A : Set ℂ}
    {a b s t : ℝ} (hst : s < t) (hbank : F '' uIcc a b ⊆ frontier A)
    (hgap : ∀ v ∈ Ioo s t, F v ∈ interior A) (h : min a b < s ∧ s < max a b) :
    False := by
  obtain ⟨v, hsv, hvm⟩ := exists_between (lt_min hst h.2)
  have hv : v ∈ Ioo s t := ⟨hsv, hvm.trans_le (min_le_left _ _)⟩
  have hv' : v ∈ uIcc a b :=
    ⟨(h.1.trans hsv).le, (hvm.trans_le (min_le_right _ _)).le⟩
  exact (hbank ⟨v, hv', rfl⟩).2 (hgap v hv)

private theorem no_span_entry_at_interior_parameter (F : ℝ → ℂ) {A : Set ℂ}
    {a b s t : ℝ} (hst : s < t) (hbank : F '' uIcc a b ⊆ frontier A)
    (hgap : ∀ v ∈ Ioo s t, F v ∈ interior A) (h : min a b < t ∧ t < max a b) :
    False := by
  obtain ⟨v, hmv, hvt⟩ := exists_between (max_lt hst h.1)
  have hv : v ∈ Ioo s t := ⟨(le_max_left _ _).trans_lt hmv, hvt⟩
  have hv' : v ∈ uIcc a b :=
    ⟨((le_max_right _ _).trans_lt hmv).le, (hvt.trans h.2).le⟩
  exact (hbank ⟨v, hv', rfl⟩).2 (hgap v hv)

private theorem endpoint_of_mem_uIcc_of_not_open {s t u : ℝ} (hu : u ∈ uIcc s t)
    (h : ¬ (min s t < u ∧ u < max s t)) : u = s ∨ u = t := by
  rcases le_total s t with hst | hts
  · rw [uIcc_of_le hst] at hu
    rw [min_eq_left hst, max_eq_right hst] at h
    by_cases hs : u = s
    · exact Or.inl hs
    · exact Or.inr (le_antisymm hu.2 (le_of_not_gt
        (fun hlt => h ⟨lt_of_le_of_ne hu.1 (Ne.symm hs), hlt⟩)))
  · rw [uIcc_comm s t, uIcc_of_le hts] at hu
    rw [min_eq_right hts, max_eq_left hts] at h
    by_cases ht : u = t
    · exact Or.inr ht
    · exact Or.inl (le_antisymm hu.2 (le_of_not_gt
        (fun hlt => h ⟨lt_of_le_of_ne hu.1 (Ne.symm ht), hlt⟩)))

/-- A line that enters a two-bank disk from the first family has a
return to the second bank. If its image agrees with the first bank's
line, use that line's parametrization for the two exits. -/
theorem exists_return_to_other_bank (D : ReturnRegion L M)
    (hiL : ∀ i, Function.Injective (L i)) (hiM : ∀ j, Function.Injective (M j))
    (hpair : ∀ i k, range (L i) = range (L k) ∨ Disjoint (range (L i)) (range (L k)))
    (hproper : ∀ i (A : Set ℂ), IsCompact A → IsCompact (L i ⁻¹' A))
    {i : ι} {w : ℝ} (hw : L i w ∈ interior D.region) :
    ∃ k : ι, ∃ a b : ℝ, a < b ∧
      (k = D.i ∨ Disjoint (range (L k)) (range (L D.i))) ∧
      L k a ∈ M D.j '' uIcc D.u D.v ∧ L k b ∈ M D.j '' uIcc D.u D.v ∧
      ∀ r ∈ Ioo a b, L k r ∈ interior D.region := by
  obtain ⟨hA, hfront, _⟩ := D.region_properties hiL hiM
  have hbank : L D.i '' uIcc D.s D.t ⊆ frontier D.region :=
    subset_union_left.trans hfront.symm.subset
  rcases hpair i D.i with he | hd
  · obtain ⟨z, hz⟩ := he.subset (mem_range_self w)
    have hz' : L D.i z ∈ interior D.region := hz.symm ▸ hw
    obtain ⟨a, b, haz, hzb, ha, hb, hgap⟩ := exists_frontier_return (L D.i)
      (L D.i).continuous hA.isClosed (hproper D.i D.region hA) hz'
    have hab := haz.trans hzb
    have hs : L D.i D.s ∈ M D.j '' uIcc D.u D.v :=
      ⟨D.u, left_mem_uIcc, D.start.symm⟩
    have ht : L D.i D.t ∈ M D.j '' uIcc D.u D.v :=
      ⟨D.v, right_mem_uIcc, D.finish.symm⟩
    have hend (v : ℝ) (hv : L D.i v ∈ frontier D.region)
        (hnot : ¬ (min D.s D.t < v ∧ v < max D.s D.t)) :
        L D.i v ∈ M D.j '' uIcc D.u D.v := by
      rcases hfront.subset hv with ⟨r, hr, hr'⟩ | ho
      · have he' : r = v := hiL _ hr'
        have hv' : v ∈ uIcc D.s D.t := he' ▸ hr
        rcases endpoint_of_mem_uIcc_of_not_open hv' hnot with hv₀ | hv₁
        · rwa [hv₀]
        · rwa [hv₁]
      · exact ho
    exact ⟨D.i, a, b, hab, Or.inl rfl,
      hend a ha (no_span_exit_at_interior_parameter _ hab hbank hgap),
      hend b hb (no_span_entry_at_interior_parameter _ hab hbank hgap), hgap⟩
  · obtain ⟨a, b, haw, hwb, ha, hb, hgap⟩ := exists_frontier_return (L i)
      (L i).continuous hA.isClosed (hproper i D.region hA) hw
    have hend (v : ℝ) (hv : L i v ∈ frontier D.region) :
        L i v ∈ M D.j '' uIcc D.u D.v :=
      (hfront.subset hv).resolve_left (fun ⟨r, _, hr⟩ =>
        disjoint_left.mp hd (mem_range_self v) ⟨r, hr⟩)
    exact ⟨i, a, b, haw.trans hwb, Or.inr hd, hend a ha, hend b hb, hgap⟩

end Bolza.G4TorusSidesReturnExit
