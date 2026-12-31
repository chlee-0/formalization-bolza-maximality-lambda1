/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesPeriodicWindow
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesBankGerm

open Set
open G4TorusSidesPeriodicWindow (exists_native_period_window)

/-- Near an interior bank point, the full native inverse image agrees
with the marked span in a local sheet of the projection. -/
theorem exists_full_bank_germ {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]
    {f : Y → Z} (hf : Continuous f) (G : C(ℝ, Y))
    (hper : Function.Periodic (f ∘ G) 1) (hi : InjOn (f ∘ G) (Ico (0 : ℝ) 1))
    {U : Set Y} (hU : IsOpen U) (hfU : InjOn f U) {s t r : ℝ}
    (hr : r ∈ Ioo (min s t) (max s t)) (hrU : G r ∈ U) :
    ∃ W : Set Y, IsOpen W ∧ G r ∈ W ∧
      ∀ y ∈ W, f y ∈ range (f ∘ G) ↔ y ∈ G '' uIcc s t := by
  let J := G ⁻¹' U ∩ Ioo (min s t) (max s t)
  have hJ : IsOpen J := (hU.preimage G.continuous).inter isOpen_Ioo
  obtain ⟨V, hV, hv, htrace⟩ := exists_native_period_window (f ∘ G)
    (hf.comp G.continuous) hper hi hJ (show r ∈ J from ⟨hrU, hr⟩)
  refine ⟨U ∩ f ⁻¹' V, hU.inter (hV.preimage hf), ⟨hrU, hv⟩, ?_⟩
  intro y hy
  constructor
  · intro h
    obtain ⟨t, ht, he⟩ := htrace ⟨hy.2, h⟩
    have he' : G t = y := hfU ht.1 hy.1 he
    exact ⟨t, ⟨ht.2.1.le, ht.2.2.le⟩, he'⟩
  · rintro ⟨t, _, rfl⟩
    exact mem_range_self t

end Bolza.G4TorusSidesBankGerm
