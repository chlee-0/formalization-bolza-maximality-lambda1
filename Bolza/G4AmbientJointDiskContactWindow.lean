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

namespace Bolza.G4AmbientJointDiskContactWindow

open Set
open G4TorusSidesReturnRegion (ReturnRegion)

private theorem lift_marks_on_region {Y : Type*} {π : ℂ → Y} {M : Set Y}
    {T A U P : Set ℂ} (hAU : A ⊆ U) (hmark : ∀ z ∈ U, π z ∈ M ↔ z ∈ T)
    (hbank : π ⁻¹' M ∩ A = P) : T ∩ A = P := by
  rw [← hbank]
  ext z
  exact ⟨fun h => ⟨(hmark z (hAU h.2)).mpr h.1, h.2⟩,
    fun h => ⟨(hmark z (hAU h.2)).mp h.1, h.2⟩⟩

/-- The two native bank identities give the exact parameter intervals
of both retained lifts on the original closed region. -/
theorem preimage_bank_intervals {Y ι κ : Type*} {π : ℂ → Y} {L M : Set Y}
    {F : ι → C(ℝ, ℂ)} {G : κ → C(ℝ, ℂ)} (E : ReturnRegion F G)
    (hiF : Function.Injective (F E.i)) (hiG : Function.Injective (G E.j))
    {U : Set ℂ} (hAU : E.region ⊆ U)
    (hU₁ : ∀ z ∈ U, π z ∈ L ↔ z ∈ range (F E.i))
    (hU₂ : ∀ z ∈ U, π z ∈ M ↔ z ∈ range (G E.j))
    (hL : π ⁻¹' L ∩ E.region = F E.i '' uIcc E.s E.t)
    (hM : π ⁻¹' M ∩ E.region = G E.j '' uIcc E.u E.v) :
    F E.i ⁻¹' E.region = uIcc E.s E.t ∧ G E.j ⁻¹' E.region = uIcc E.u E.v := by
  have read_interval (H : ℝ → ℂ) (hi : Function.Injective H) {a b : ℝ}
      (h : range H ∩ E.region = H '' uIcc a b) : H ⁻¹' E.region = uIcc a b := by
    refine Subset.antisymm ?_ ?_
    · intro r hr
      obtain ⟨v, hv, he⟩ := h.subset ⟨mem_range_self r, hr⟩
      have hvr : v = r := hi he
      exact hvr ▸ hv
    · intro r hr
      exact (h.symm.subset (mem_image_of_mem H hr)).2
  exact ⟨read_interval _ hiF (lift_marks_on_region hAU hU₁ hL),
    read_interval _ hiG (lift_marks_on_region hAU hU₂ hM)⟩

/-- In the injective neighborhood, remove just the unwanted common
contacts of the two full lifts. No point of the closed region is lost. -/
theorem exists_isolated_contact_window {Y ι κ : Type*} {π : ℂ → Y} {L M : Set Y}
    {F : ι → C(ℝ, ℂ)} {G : κ → C(ℝ, ℂ)} (E : ReturnRegion F G)
    {U : Set ℂ} (hU : IsOpen U) (hAU : E.region ⊆ U) (hi : InjOn π U)
    (hU₁ : ∀ z ∈ U, π z ∈ L ↔ z ∈ range (F E.i))
    (hU₂ : ∀ z ∈ U, π z ∈ M ↔ z ∈ range (G E.j))
    (hL : π ⁻¹' L ∩ E.region = F E.i '' uIcc E.s E.t)
    (hM : π ⁻¹' M ∩ E.region = G E.j '' uIcc E.u E.v)
    (hfin : (L ∩ M).Finite) :
    ∃ V : Set ℂ, IsOpen V ∧ E.region ⊆ V ∧ V ⊆ U ∧
      (range (F E.i) ∩ range (G E.j)) ∩ V = {F E.i E.s, F E.i E.t} := by
  let C := range (F E.i) ∩ range (G E.j)
  let P : Set ℂ := {F E.i E.s, F E.i E.t}
  have hCA : C ∩ E.region = P := by
    calc
      C ∩ E.region = (range (F E.i) ∩ E.region) ∩ (range (G E.j) ∩ E.region) := by
        ext z
        exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, ⟨h.1.2, h.2⟩⟩,
          fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩⟩
      _ = P := by
        rw [lift_marks_on_region hAU hU₁ hL, lift_marks_on_region hAU hU₂ hM]
        exact E.meet
  have hCU : (C ∩ U).Finite := by
    apply (Set.finite_image_iff (hi.mono (show C ∩ U ⊆ U from inter_subset_right))).mp
    apply hfin.subset
    rintro z ⟨w, hw, rfl⟩
    exact ⟨(hU₁ w hw.2).mpr hw.1.1, (hU₂ w hw.2).mpr hw.1.2⟩
  let V := U \ ((C ∩ U) \ P)
  have hAV : E.region ⊆ V := by
    intro z hz
    exact ⟨hAU hz, fun h => h.2 (hCA.subset ⟨h.1.1, hz⟩)⟩
  refine ⟨V, hU.sdiff (hCU.subset sdiff_subset).isClosed, hAV, sdiff_subset, ?_⟩
  change C ∩ V = P
  exact Subset.antisymm (fun z hz => by
    by_contra h
    exact hz.2.2 ⟨⟨hz.1, hz.2.1⟩, h⟩)
    (fun z hz => ⟨(hCA.symm.subset hz).1, hAV (hCA.symm.subset hz).2⟩)

end Bolza.G4AmbientJointDiskContactWindow
