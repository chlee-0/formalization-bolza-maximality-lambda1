/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Convex.GaugeRescale
public import Bolza.ThinPartFermi
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyFrontierEdgesCover

open Set Topology Metric
open ThinPartFermi (Plane)

/-- The frontier of a bounded convex plane region with interior is
preconnected and has at least two points. -/
theorem frontier_preconnected_not_subsingleton {K : Set Plane} (hK : IsCompact K)
    (hv : Convex ℝ K) (hn : (interior K).Nonempty) :
    IsPreconnected (frontier K) ∧ ¬ (frontier K).Subsingleton := by
  obtain ⟨e, _, _, he⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hv hn hK.isBounded
  have hdim : 1 < Module.rank ℝ Plane := by
    rw [← Module.finrank_eq_rank]
    norm_num [Module.finrank_prod]
  have hpre : IsPreconnected (sphere (0 : Plane) 1) := isPreconnected_sphere hdim _ _
  have hs : ¬ (sphere (0 : Plane) 1).Subsingleton := by
    have hp : ((1, 0) : Plane) ∈ sphere (0 : Plane) 1 := by
      rw [mem_sphere_zero_iff_norm]
      norm_num [Prod.norm_def, Real.norm_eq_abs]
    have hq : ((-1, 0) : Plane) ∈ sphere (0 : Plane) 1 := by
      rw [mem_sphere_zero_iff_norm]
      norm_num [Prod.norm_def, Real.norm_eq_abs]
    intro h
    have heq := congrArg Prod.fst (h hp hq)
    norm_num at heq
  constructor
  · have hc := hpre.image e.symm e.symm.continuous.continuousOn
    rw [← he, image_image] at hc
    simpa only [Function.comp_def, e.symm_apply_apply, image_id', id_eq] using hc
  · intro h
    apply hs
    rw [← he]
    exact h.image _

/-- A finite set of additional points cannot complete a proper closed
subset to a nontrivial preconnected set. -/
theorem eq_of_closed_cover_with_finite_points {E : Type*} [TopologicalSpace E] [T1Space E]
    {T U V : Set E} (hT : IsPreconnected T) (hn : ¬ T.Subsingleton)
    (hU : IsClosed U) (hV : V.Finite) (hcover : T = V ∪ U) : T = U := by
  apply Set.Subset.antisymm ?_ (hcover.symm ▸ subset_union_right)
  intro p hp
  by_contra! hpU
  let R : Set E := U ∪ (V \ {p})
  have hR : IsClosed R := hU.union (hV.subset sdiff_subset).isClosed
  have hnot : p ∉ R := fun hr => hr.elim hpU (fun hp' => hp'.2 (mem_singleton p))
  have hsub : T ⊆ {p} ∪ R := by
    intro q hq
    by_cases he : q = p
    · exact Or.inl (mem_singleton_iff.mpr he)
    · rw [hcover] at hq
      exact Or.inr (hq.elim (fun hVq => Or.inr ⟨hVq, he⟩) Or.inl)
  have hempty : T ∩ ({p} ∩ R) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro q ⟨_, hq, hr⟩
    exact hnot ((mem_singleton_iff.mp hq) ▸ hr)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hT _ _ isClosed_singleton hR hsub hempty with h | h
  · exact hn fun _ ha _ hb => (mem_singleton_iff.mp (h ha)).trans (mem_singleton_iff.mp (h hb)).symm
  · exact hnot (h hp)

end Bolza.PaperSkeleton.BersDraft.CutTopologyFrontierEdgesCover
