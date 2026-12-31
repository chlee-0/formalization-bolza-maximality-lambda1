/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Instances.Real.Lemmas

public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyFiniteBoundary

open Set Topology

variable {E ι : Type*} [TopologicalSpace E] [Finite ι]

/-- A boundary point of the intersection is in the base frontier or has
an active inequality. The finiteness makes all strict inequalities open
jointly. -/
theorem frontier_subset_active {K : Set E} (hK : IsClosed K)
    (f : ι → E → ℝ) (hf : ∀ i, Continuous (f i)) :
    let P := K ∩ ⋂ i, {z | 0 ≤ f i z}
    frontier P ⊆ (P ∩ frontier K) ∪ ⋃ i, P ∩ {z | f i z = 0} := by
  dsimp only
  let F := ⋂ i, {z : E | 0 ≤ f i z}
  have hF : IsClosed F := by
    exact isClosed_iInter fun i => isClosed_le continuous_const (hf i)
  intro z hz
  have hzP : z ∈ K ∩ F := by
    have hcl := frontier_subset_closure hz
    rwa [(hK.inter hF).closure_eq] at hcl
  by_cases hk : z ∈ frontier K
  · exact Or.inl ⟨hzP, hk⟩
  · right
    by_contra h
    have hzint : z ∈ interior K := by
      by_contra hn
      exact hk ⟨subset_closure hzP.1, hn⟩
    have hstrict (i : ι) : 0 < f i z := by
      have hle : 0 ≤ f i z := mem_iInter.mp hzP.2 i
      by_contra! hn
      exact h (mem_iUnion.mpr ⟨i, hzP, le_antisymm hn hle⟩)
    let U := interior K ∩ ⋂ i, {p : E | 0 < f i p}
    have hU : IsOpen U := isOpen_interior.inter
      (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hf i))
    have hsub : U ⊆ K ∩ F := by
      intro p hp
      exact ⟨interior_subset hp.1,
        mem_iInter.mpr fun i => (show 0 < f i p from mem_iInter.mp hp.2 i).le⟩
    exact hz.2 (interior_maximal hsub hU ⟨hzint, mem_iInter.mpr hstrict⟩)

end Bolza.PaperSkeleton.BersDraft.CutTopologyFiniteBoundary
