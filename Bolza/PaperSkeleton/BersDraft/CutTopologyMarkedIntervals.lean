/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyMarkedIntervals

open Set

/-- Every point in a closed interval with marked endpoints belongs to an
interval between consecutive marks. At the right endpoint take the final interval. -/
theorem exists_consecutive_bracket (S : Set ℝ) (hS : S.Finite) {a b t : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) (ht : t ∈ Icc a b) :
    ∃ u ∈ S, ∃ v ∈ S, u < v ∧ t ∈ Icc u v ∧ Disjoint S (Ioo u v) := by
  by_cases htb : t < b
  · let L := S ∩ Iic t
    let R := S ∩ Ioi t
    have hL : L.Nonempty := ⟨a, ha, ht.1⟩
    have hR : R.Nonempty := ⟨b, hb, htb⟩
    obtain ⟨u, hu, humax⟩ := Set.exists_max_image L id
      (hS.subset inter_subset_left) hL
    obtain ⟨v, hv, hvmin⟩ := Set.exists_min_image R id
      (hS.subset inter_subset_left) hR
    have hu' : u ∈ S ∧ u ≤ t := hu
    have hv' : v ∈ S ∧ t < v := hv
    refine ⟨u, hu'.1, v, hv'.1, hu'.2.trans_lt hv'.2, ⟨hu'.2, hv'.2.le⟩, ?_⟩
    apply Set.disjoint_left.mpr
    intro w hw hw'
    rcases le_or_gt w t with h | h
    · exact (not_le_of_gt hw'.1) (humax w ⟨hw, h⟩)
    · exact (not_le_of_gt hw'.2) (hvmin w ⟨hw, h⟩)
  · have he : t = b := le_antisymm ht.2 (le_of_not_gt htb)
    let L := S ∩ Iio b
    have hL : L.Nonempty := ⟨a, ha, hab⟩
    obtain ⟨u, hu, humax⟩ := Set.exists_max_image L id
      (hS.subset inter_subset_left) hL
    have hu' : u ∈ S ∧ u < b := hu
    refine ⟨u, hu'.1, b, hb, hu'.2, ?_, ?_⟩
    · rw [he]
      exact ⟨hu'.2.le, le_rfl⟩
    · apply Set.disjoint_left.mpr
      intro w hw hw'
      exact (not_le_of_gt hw'.1) (humax w ⟨hw, hw'.2⟩)

/-- The distance equality along a real line is its ordinary closed interval. -/
theorem mem_Icc_of_dist_add {u v w : ℝ} (huv : u ≤ v)
    (h : dist u w + dist w v = dist u v) : w ∈ Icc u v := by
  rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr huv)] at h
  constructor
  · by_contra! hw
    rw [abs_of_pos (sub_pos.mpr hw), abs_of_nonpos (sub_nonpos.mpr (hw.le.trans huv))] at h
    linarith
  · by_contra! hw
    rw [abs_of_nonpos (sub_nonpos.mpr (huv.trans hw.le)), abs_of_pos (sub_pos.mpr hw)] at h
    linarith

theorem dist_add_of_mem_Icc {u v w : ℝ} (h : w ∈ Icc u v) :
    dist u w + dist w v = dist u v := by
  simp only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h.1),
    abs_of_nonpos (sub_nonpos.mpr h.2), abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
  ring

end Bolza.PaperSkeleton.BersDraft.CutTopologyMarkedIntervals
