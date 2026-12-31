/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Subpath

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesTrimGerm

open Set Topology

/-- After trimming an embedded arc, the discarded closed tails can be
excluded by an open neighborhood of every strictly retained point. -/
theorem exists_subpath_germ {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {a b : Y} (p : Path a b) (hp : Function.Injective p)
    {s t u : unitInterval} (hs : s < u) (ht : u < t) :
    ∃ W : Set Y, IsOpen W ∧ p u ∈ W ∧ W ∩ range p ⊆ range (p.subpath s t) := by
  let tails := Iic s ∪ Ici t
  have hc : IsClosed tails := isClosed_Iic.union isClosed_Ici
  let W := (p '' tails)ᶜ
  have hW : IsOpen W := (hc.isCompact.image p.continuous).isClosed.isOpen_compl
  have hu : p u ∈ W := by
    rintro ⟨v, hv, he⟩
    have htail : u ∈ tails := (hp he) ▸ hv
    rcases htail with hl | hr
    · exact (not_le_of_gt hs) hl
    · exact (not_le_of_gt ht) hr
  refine ⟨W, hW, hu, ?_⟩
  rintro _ ⟨hz, ⟨v, rfl⟩⟩
  rw [Path.range_subpath_of_le p s t (hs.trans ht).le]
  have hv : v ∉ tails := fun h => hz (mem_image_of_mem p h)
  exact mem_image_of_mem p
    ⟨le_of_not_ge (fun h => hv (Or.inl h)), le_of_not_ge (fun h => hv (Or.inr h))⟩

end Bolza.G4TorusSidesTrimGerm
