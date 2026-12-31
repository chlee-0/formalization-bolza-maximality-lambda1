/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusMarkedDiskPosition

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesMarkedDiskDescent

open Set Metric Topology TauCeti PaperSkeleton.Model
open G4AnnulusMarkedDiskPosition (MarkedDisk)
open G4TorusSidesCrosscutRim

private theorem image_disk_eq_range {Y Z : Type*} [TopologicalSpace Y]
    {A : Set Y} (D : Disk ≃ₜ A) (f : Y → Z) :
    f '' A = range (fun v : Disk => f (D v).val) := by
  apply Subset.antisymm
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨v, hv⟩ := D.surjective ⟨w, hw⟩
    exact ⟨v, congrArg (fun y : A => f y.val) hv⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨(D v).val, (D v).property, rfl⟩

/-- An injective restriction of an open projection carries a jointly
marked disk downstairs. Both marked interior contacts stay interior
and distinct. Use the full inverse images of the two traces. -/
theorem exists_projected_marked_disk {Y : Type*} [TopologicalSpace Y] {X : Surface}
    {f : Y → X.carrier} (hf : Continuous f) (ho : IsOpenMap f)
    {A : Set Y} (D : Disk ≃ₜ A) (hi : InjOn f A) {P K : Set X.carrier}
    {a b c d : ℂ} (u : Path a b) (v : Path c d)
    (hu : u.IsCrosscut (ball (0 : ℂ) 1)) (hv : v.IsCrosscut (ball (0 : ℂ) 1))
    (hP : f ⁻¹' P ∩ A =
      range (fun t : unitInterval => (D ⟨u t, cut_subset_disk hu (mem_range_self t)⟩).val))
    (hK : f ⁻¹' K ∩ A ⊆
      range (fun t : unitInterval => (D ⟨v t, cut_subset_disk hv (mem_range_self t)⟩).val))
    {x y : Y}
    (hx : x ∈ (f ⁻¹' P ∩ f ⁻¹' K) ∩ interior A)
    (hy : y ∈ (f ⁻¹' P ∩ f ⁻¹' K) ∩ interior A) (hne : x ≠ y) :
    ∃ B : Set X.carrier, Nonempty (MarkedDisk (X := X) P K B) ∧
      f x ∈ (P ∩ K) ∩ interior B ∧ f y ∈ (P ∩ K) ∩ interior B ∧ f x ≠ f y := by
  let F (w : Disk) := f (D w).val
  have hF : Continuous F := hf.comp (continuous_subtypeVal.comp D.continuous)
  have hFi : Function.Injective F := by
    intro w z he
    exact D.injective (Subtype.ext (hi (D w).property (D z).property he))
  letI diskCompact : CompactSpace Disk :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  let E := (hF.isClosedEmbedding hFi).isEmbedding.toHomeomorph
  have hB : f '' A = range F := image_disk_eq_range D f
  have hinside : f '' interior A ⊆ interior (range F) :=
    interior_maximal ((image_mono interior_subset).trans hB.subset) (ho _ isOpen_interior)
  refine ⟨range F, ⟨⟨E, a, b, c, d, u, v, hu, hv, ?_, ?_⟩⟩,
    ⟨hx.1, hinside (mem_image_of_mem f hx.2)⟩,
    ⟨hy.1, hinside (mem_image_of_mem f hy.2)⟩,
    fun he => hne (hi (interior_subset hx.2) (interior_subset hy.2) he)⟩
  · apply Subset.antisymm
    · rintro _ ⟨hz, ⟨w, rfl⟩⟩
      have h : (D w).val ∈ f ⁻¹' P ∩ A := ⟨hz, (D w).property⟩
      rw [hP] at h
      obtain ⟨i, hi'⟩ := h
      exact ⟨i, congrArg f hi'⟩
    · rintro _ ⟨i, rfl⟩
      let w : Disk := ⟨u i, cut_subset_disk hu (mem_range_self i)⟩
      have h : (D w).val ∈ f ⁻¹' P ∩ A := hP.symm.subset (mem_range_self i)
      exact ⟨h.1, mem_range_self w⟩
  · rintro _ ⟨hz, ⟨w, rfl⟩⟩
    obtain ⟨i, hi'⟩ := hK ⟨hz, (D w).property⟩
    exact ⟨i, congrArg f hi'⟩

end Bolza.G4TorusSidesMarkedDiskDescent
