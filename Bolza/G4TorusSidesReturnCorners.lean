/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesReturnRegion

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesReturnCorners

open Set Topology TauCeti
open G4TorusSidesReturnRegion

private theorem left_endpoint_of_equal_spans {a b c d : ℝ}
    (h : uIcc a b = uIcc c d) : a = c ∨ a = d := by
  have hle := uIcc_subset_uIcc_iff_le.mp h.subset
  have hge := uIcc_subset_uIcc_iff_le.mp h.symm.subset
  have hmin := le_antisymm hge.1 hle.1
  have hmax := le_antisymm hle.2 hge.2
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab] at hmin
    rcases le_total c d with hcd | hdc
    · exact Or.inl (hmin.trans (min_eq_left hcd))
    · exact Or.inr (hmin.trans (min_eq_right hdc))
  · rw [max_eq_left hba] at hmax
    rcases le_total c d with hcd | hdc
    · exact Or.inr (hmax.trans (max_eq_right hcd))
    · exact Or.inl (hmax.trans (max_eq_left hdc))

variable {ι κ : Type*} {L : ι → C(ℝ, ℂ)} {M : κ → C(ℝ, ℂ)}

/-- Cutting back to the subspan between the new endpoints leaves at
least one of the old corners outside the shortened opposite bank. -/
theorem old_corner_outside_shortened_bank (D : ReturnRegion L M)
    (hiL : ∀ i, Function.Injective (L i)) (hiM : ∀ j, Function.Injective (M j))
    {k : ι} (hk : k = D.i ∨ Disjoint (range (L k)) (range (L D.i)))
    {a b u v : ℝ} (hab : a < b)
    (hu : u ∈ uIcc D.u D.v) (hv : v ∈ uIcc D.u D.v)
    (ha : L k a = M D.j u) (hb : L k b = M D.j v)
    (hgap : ∀ r ∈ Ioo a b, L k r ∈ interior D.region) :
    ¬ (L D.i D.s ∈ M D.j '' uIcc u v ∧ L D.i D.t ∈ M D.j '' uIcc u v) := by
  rintro ⟨⟨r, hr, hr'⟩, ⟨z, hz, hz'⟩⟩
  have hr₀ := hiM D.j (hr'.trans D.start)
  have hz₀ := hiM D.j (hz'.trans D.finish)
  have hrev : uIcc D.u D.v ⊆ uIcc u v := uIcc_subset_uIcc (hr₀ ▸ hr) (hz₀ ▸ hz)
  have he := (uIcc_subset_uIcc hu hv).antisymm hrev
  have he₀ : u = D.u ∨ u = D.v := left_endpoint_of_equal_spans he
  have he₁ : v = D.u ∨ v = D.v :=
    left_endpoint_of_equal_spans ((uIcc_comm v u).trans he)
  have ha' : L k a = L D.i D.s ∨ L k a = L D.i D.t :=
    he₀.imp (fun h => ha.trans ((congrArg (M D.j) h).trans D.start.symm))
      (fun h => ha.trans ((congrArg (M D.j) h).trans D.finish.symm))
  have hb' : L k b = L D.i D.s ∨ L k b = L D.i D.t :=
    he₁.imp (fun h => hb.trans ((congrArg (M D.j) h).trans D.start.symm))
      (fun h => hb.trans ((congrArg (M D.j) h).trans D.finish.symm))
  rcases hk with rfl | hd
  · have hin (c : ℝ) (hc : L D.i c = L D.i D.s ∨ L D.i c = L D.i D.t) :
        c ∈ uIcc D.s D.t := by
      rcases hc with hc | hc
      · rw [hiL D.i hc]
        exact left_mem_uIcc
      · rw [hiL D.i hc]
        exact right_mem_uIcc
    have hsub := uIcc_subset_uIcc (hin a ha') (hin b hb')
    obtain ⟨w, hw⟩ := exists_between hab
    have hw' : L D.i w ∈ D.rim := Or.inl ⟨w, hsub (mem_uIcc_of_le hw.1.le hw.2.le), rfl⟩
    have hfront := (D.region_properties hiL hiM).2.1
    exact (hfront.symm.subset hw').2 (hgap w hw)
  · exact disjoint_left.mp hd (mem_range_self a)
      (ha'.elim (fun h => ⟨D.s, h.symm⟩) (fun h => ⟨D.t, h.symm⟩))

end Bolza.G4TorusSidesReturnCorners
