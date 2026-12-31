/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesPeriodicWindow

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskRetainedMarks

open Set Topology
open G4TorusSidesPeriodicWindow (exists_native_period_window)

/-- Refine the injective tube so that the full native mark is read
by the retained lift throughout it. The bank identity supplies the
correct lift at every point of the closed region, including its feet. -/
theorem exists_retained_mark_window {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f : ℂ → Y} (hf : Continuous f) (G : C(ℝ, ℂ)) {L : Set Y}
    (hL : IsClosed L) (htrace : range (f ∘ G) = L)
    (hper : Function.Periodic (f ∘ G) 1)
    (hpi : InjOn (f ∘ G) (Ico (0 : ℝ) 1))
    {I U : Set ℂ} (hU : IsOpen U) (hIU : I ⊆ U) (hi : InjOn f U)
    (hmark : f ⁻¹' L ∩ I ⊆ range G) :
    ∃ V : Set ℂ, IsOpen V ∧ I ⊆ V ∧ V ⊆ U ∧
      ∀ z ∈ V, f z ∈ L ↔ z ∈ range G := by
  let C : Set ℂ := {z | f z ∈ L ↔ z ∈ range G}
  have hforward {z : ℂ} (hz : z ∈ range G) : f z ∈ L := by
    obtain ⟨t, rfl⟩ := hz
    exact htrace.subset (mem_range_self t)
  refine ⟨interior (U ∩ C), isOpen_interior, ?_, interior_subset.trans inter_subset_left,
    fun _ hz => (interior_subset hz).2⟩
  intro z hz
  by_cases hzL : f z ∈ L
  · obtain ⟨r, hr⟩ := hmark ⟨hzL, hz⟩
    have hrU : r ∈ G ⁻¹' U := by
      change G r ∈ U
      rw [hr]
      exact hIU hz
    obtain ⟨W, hW, hrW, hWtrace⟩ := exists_native_period_window (f ∘ G)
      (hf.comp G.continuous) hper hpi (hU.preimage G.continuous) hrU
    have hsub : U ∩ f ⁻¹' W ⊆ U ∩ C := by
      intro y hy
      refine ⟨hy.1, ⟨?_, hforward⟩⟩
      intro hyL
      obtain ⟨t, ht, he⟩ := hWtrace ⟨hy.2, htrace.symm.subset hyL⟩
      have htU : G t ∈ U := ht
      exact ⟨t, hi htU hy.1 he⟩
    have hzW : f z ∈ W := by simpa only [Function.comp_apply, hr] using hrW
    exact interior_maximal hsub (hU.inter (hW.preimage hf)) ⟨hIU hz, hzW⟩
  · have hsub : U \ f ⁻¹' L ⊆ U ∩ C := by
      intro y hy
      exact ⟨hy.1, ⟨fun he => (hy.2 he).elim, hforward⟩⟩
    exact interior_maximal hsub (hU.sdiff (hL.preimage hf)) ⟨hIU hz, hzL⟩

end Bolza.G4AmbientJointDiskRetainedMarks
