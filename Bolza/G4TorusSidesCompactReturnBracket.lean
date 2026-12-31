/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesCompactReturnBracket

open Set Metric Topology

private theorem outside_compact_brackets {S : Set ℝ} (hS : IsCompact S) (u : ℝ) :
    ∃ l r : ℝ, l < u ∧ u < r ∧ l ∉ S ∧ r ∉ S := by
  obtain ⟨R, hR, hSR⟩ := hS.isBounded.subset_closedBall_lt (0 : ℝ) u
  refine ⟨u - (R + 1), u + (R + 1), by linarith, by linarith, ?_, ?_⟩
  · intro h
    have he := mem_closedBall.mp (hSR h)
    rw [Real.dist_eq, abs_le] at he
    linarith only [he.1]
  · intro h
    have he := mem_closedBall.mp (hSR h)
    rw [Real.dist_eq, abs_le] at he
    linarith only [he.2]

/-- A visit to the interior of a closed region has two nearest
boundary hits if the preimage of the closed region is compact. -/
theorem exists_frontier_return {Y : Type*} [TopologicalSpace Y]
    (H : ℝ → Y) (hH : Continuous H) {A : Set Y} (hA : IsClosed A)
    (hcompact : IsCompact (H ⁻¹' A)) {u : ℝ} (hu : H u ∈ interior A) :
    ∃ s t : ℝ, s < u ∧ u < t ∧ H s ∈ frontier A ∧ H t ∈ frontier A ∧
      ∀ w ∈ Ioo s t, H w ∈ interior A := by
  let V := H ⁻¹' interior A
  have hV : IsOpen V := isOpen_interior.preimage hH
  have hVA : V ⊆ H ⁻¹' A := preimage_mono interior_subset
  have huV : u ∈ V := hu
  obtain ⟨l, r, hlu, hur, hl, hr⟩ := outside_compact_brackets hcompact u
  let L := Icc l u \ V
  let R := Icc u r \ V
  have hL : IsCompact L := isCompact_Icc.inter_right hV.isClosed_compl
  have hR : IsCompact R := isCompact_Icc.inter_right hV.isClosed_compl
  obtain ⟨s, hs, hsmax⟩ := hL.exists_isGreatest ⟨l, ⟨le_rfl, hlu.le⟩,
    fun h => hl (hVA h)⟩
  obtain ⟨t, ht, htmin⟩ := hR.exists_isLeast ⟨r, ⟨hur.le, le_rfl⟩,
    fun h => hr (hVA h)⟩
  have hsu : s < u := lt_of_le_of_ne hs.1.2 (fun he => hs.2 (he.symm ▸ huV))
  have hut : u < t := lt_of_le_of_ne ht.1.1 (fun he => ht.2 (he ▸ huV))
  have hspan : Ioo s t ⊆ V := by
    intro w hw
    by_contra hn
    rcases le_total w u with hw' | hw'
    · exact hw.1.not_ge (hsmax (show w ∈ L from ⟨⟨hs.1.1.trans hw.1.le, hw'⟩, hn⟩))
    · exact hw.2.not_ge (htmin (show w ∈ R from ⟨⟨hw', hw.2.le.trans ht.1.2⟩, hn⟩))
  have hcl : closure (Ioo s t) ⊆ H ⁻¹' A :=
    closure_minimal (hspan.trans hVA) (hA.preimage hH)
  rw [closure_Ioo (hsu.trans hut).ne] at hcl
  rw [hA.frontier_eq]
  exact ⟨s, t, hsu, hut, ⟨hcl ⟨le_rfl, (hsu.trans hut).le⟩, hs.2⟩,
    ⟨hcl ⟨(hsu.trans hut).le, le_rfl⟩, ht.2⟩, hspan⟩

end Bolza.G4TorusSidesCompactReturnBracket
