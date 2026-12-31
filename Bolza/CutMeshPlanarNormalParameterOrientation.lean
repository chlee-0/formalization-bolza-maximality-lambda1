/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalParameterOrientation

open Set

/-- Two injective interval parameters that send the middle level to the
same mark and agree on its lower side must have the same orientation. -/
theorem same_orientation_of_half_test {r : ℝ} (hr : 0 < r)
    (f g : ↥(Icc (-r) r) → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfi : Function.Injective f) (hgi : Function.Injective g)
    (c : ℝ) (hf₀ : f ⟨0, neg_nonpos.mpr hr.le, hr.le⟩ = c)
    (hg₀ : g ⟨0, neg_nonpos.mpr hr.le, hr.le⟩ = c)
    (hhalf : ∀ t, f t ≤ c ↔ g t ≤ c) :
    (StrictMono f ∧ StrictMono g) ∨ (StrictAnti f ∧ StrictAnti g) := by
  have hneg : -r < 0 := neg_lt_zero.mpr hr
  letI orderedEnds : Fact (-r ≤ r) := ⟨hneg.le.trans hr.le⟩
  let s : ↥(Icc (-r) r) := ⟨-r, le_rfl, hneg.le.trans hr.le⟩
  let t : ↥(Icc (-r) r) := ⟨0, hneg.le, hr.le⟩
  have hst : s < t := hneg
  have hfc : f t = c := hf₀
  have hgc : g t = c := hg₀
  rcases hf.strictMono_of_inj_boundedOrder' hfi with hF | hF <;>
    rcases hg.strictMono_of_inj_boundedOrder' hgi with hG | hG
  · exact Or.inl ⟨hF, hG⟩
  · have hf' := hF hst
    have hg' := hG hst
    rw [hfc] at hf'
    rw [hgc] at hg'
    exact (hg'.not_ge ((hhalf s).mp hf'.le)).elim
  · have hf' := hF hst
    have hg' := hG hst
    rw [hfc] at hf'
    rw [hgc] at hg'
    exact (hf'.not_ge ((hhalf s).mpr hg'.le)).elim
  · exact Or.inr ⟨hF, hG⟩

end Bolza.CutMeshPlanarNormalParameterOrientation
