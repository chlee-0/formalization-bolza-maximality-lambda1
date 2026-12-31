/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Hausdorff

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesConsecutiveContacts

open Set

/-- A finite ordered contact set with two different marks has an
adjacent pair with different marks. Keep the pair inside the span
of the original contacts. -/
theorem exists_adjacent_distinct_marks {Y : Type*} (f : ℝ → Y)
    {S : Set ℝ} (hS : S.Finite) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a < b) (hne : f a ≠ f b) :
    ∃ s t : ℝ, s ∈ S ∧ t ∈ S ∧ a ≤ s ∧ s < t ∧ t ≤ b ∧
      f s ≠ f t ∧ Disjoint (Ioo s t) S := by
  let U := {u ∈ S ∩ Icc a b | f u ≠ f a}
  have hU : U.Finite := hS.subset (fun _ hu => hu.1.1)
  have hbU : b ∈ U := ⟨⟨hb, hab.le, le_rfl⟩, hne.symm⟩
  obtain ⟨t, ht, hmin⟩ := hU.isCompact.exists_isLeast ⟨b, hbU⟩
  have hat : a < t := lt_of_le_of_ne ht.1.2.1 (fun he => ht.2 (congrArg f he.symm))
  let V := S ∩ Ico a t
  have hV : V.Finite := hS.inter_of_left _
  have haV : a ∈ V := ⟨ha, le_rfl, hat⟩
  obtain ⟨s, hs, hmax⟩ := hV.isCompact.exists_isGreatest ⟨a, haV⟩
  have hfa : f s = f a := by
    by_contra hn
    exact hs.2.2.not_ge (hmin (show s ∈ U from
      ⟨⟨hs.1, hs.2.1, hs.2.2.le.trans ht.1.2.2⟩, hn⟩))
  refine ⟨s, t, hs.1, ht.1.1, hs.2.1, hs.2.2, ht.1.2.2, ?_, ?_⟩
  · rw [hfa]
    exact ht.2.symm
  · exact disjoint_left.mpr (fun w hw hwS =>
      hw.1.not_ge (hmax (show w ∈ V from ⟨hwS, hs.2.1.trans hw.1.le, hw.2⟩)))

end Bolza.G4TorusSidesConsecutiveContacts
