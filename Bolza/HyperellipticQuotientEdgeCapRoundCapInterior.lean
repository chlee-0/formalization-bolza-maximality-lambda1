/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientEdgeCapRoundCapOrder
import all Bolza.CutMeshPlanarNormalSphereCapInversion
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientEdgeCapRoundCapInterior

open Set Metric Topology
open CutMeshPlanarNormalSphereCapInversion (includeComplex complex_mem_image_iff)
open HyperellipticQuotientEdgeCapRoundCapOrder (roundCap)

def roundModel (c : Fin 3 → ℂ) (r : Fin 3 → ℝ) : Set ℂ :=
  closedBall (c 0) (r 0) \ (ball (c 1) (r 1) ∪ ball (c 2) (r 2))

private theorem includeEmbedding : IsOpenEmbedding includeComplex :=
  OnePoint.isOpenEmbedding_coe

private theorem interior_include (A : Set ℂ) :
    interior (includeComplex '' A) = includeComplex '' interior A := by
  have hs : interior (includeComplex '' A) ⊆ range includeComplex :=
    interior_subset.trans (image_subset_range _ _)
  rw [← image_preimage_eq_of_subset hs,
    includeEmbedding.isOpenMap.preimage_interior_eq_interior_preimage includeEmbedding.continuous,
    preimage_image_eq _ includeEmbedding.injective]

private theorem closure_include_ball (c : ℂ) {r : ℝ} (hr : r ≠ 0) :
    closure (includeComplex '' ball c r) = includeComplex '' closedBall c r := by
  refine Subset.antisymm
    (closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall c r).image includeEmbedding.continuous).isClosed) ?_
  rw [← closure_ball c hr]
  exact image_closure_subset_closure_image includeEmbedding.continuous

private theorem interior_roundCap (c : Fin 3 → ℂ) (r : Fin 3 → ℝ) (hr : ∀ i, 0 < r i)
    (i : Fin 3) :
    interior (roundCap c r i) =
      if i = 0 then (includeComplex '' closedBall (c i) (r i))ᶜ
      else includeComplex '' ball (c i) (r i) := by
  by_cases hi : i = 0
  · rw [roundCap, if_pos hi, if_pos hi, interior_compl, closure_include_ball _ (hr i).ne']
  · rw [roundCap, if_neg hi, if_neg hi, interior_include, interior_closedBall _ (hr i).ne']

/-- The frontiers of the ordered caps are their exact circles in the
finite chart, including the frontier of the exterior cap. -/
theorem frontier_roundCap (c : Fin 3 → ℂ) (r : Fin 3 → ℝ) (hr : ∀ i, 0 < r i)
    (i : Fin 3) :
    frontier (roundCap c r i) = includeComplex '' sphere (c i) (r i) := by
  by_cases hi : i = 0
  · rw [roundCap, if_pos hi, frontier_compl, frontier, closure_include_ball _ (hr i).ne',
      interior_include, isOpen_ball.interior_eq, ← image_sdiff includeEmbedding.injective,
      closedBall_sdiff_ball]
  · have hclosed := ((isCompact_closedBall (c i) (r i)).image includeEmbedding.continuous).isClosed
    rw [roundCap, if_neg hi, frontier, hclosed.closure_eq, interior_include,
      interior_closedBall _ (hr i).ne', ← image_sdiff includeEmbedding.injective, closedBall_sdiff_ball]

/-- The compact planar pants are the complement of the three cap
interiors in the finite chart. -/
theorem roundCap_complement_interiors (c : Fin 3 → ℂ) (r : Fin 3 → ℝ) (hr : ∀ i, 0 < r i) :
    (⋃ i, interior (roundCap c r i))ᶜ = includeComplex '' roundModel c r := by
  ext z
  induction z using OnePoint.rec with
  | infty =>
    have hi : (OnePoint.infty : OnePoint ℂ) ∈ interior (roundCap c r 0) := by
      rw [interior_roundCap c r hr, if_pos rfl]
      rintro ⟨p, _, hp⟩
      exact OnePoint.coe_ne_infty p hp
    constructor
    · intro h
      exact (h (mem_iUnion.mpr ⟨0, hi⟩)).elim
    · rintro ⟨p, _, hp⟩
      exact (OnePoint.coe_ne_infty p hp).elim
  | coe p =>
    have he : (∀ i, includeComplex p ∉ interior (roundCap c r i)) ↔
        p ∈ roundModel c r := by
      constructor
      · intro h
        have h₀ := h 0
        have h₁ := h 1
        have h₂ := h 2
        simp only [interior_roundCap c r hr, if_pos (show (0 : Fin 3) = 0 from rfl), if_true,
          if_neg (show (1 : Fin 3) ≠ 0 by decide +kernel),
          if_neg (show (2 : Fin 3) ≠ 0 by decide +kernel),
          mem_compl_iff, complex_mem_image_iff, not_not] at h₀ h₁ h₂
        exact ⟨h₀, fun he => he.elim h₁ h₂⟩
      · intro hp i
        fin_cases i
        · change includeComplex p ∉ interior (roundCap c r 0)
          simpa only [interior_roundCap c r hr, if_pos (show (0 : Fin 3) = 0 from rfl), if_true, mem_compl_iff,
            complex_mem_image_iff, not_not] using hp.1
        · change includeComplex p ∉ interior (roundCap c r 1)
          simpa only [interior_roundCap c r hr,
            if_neg (show (1 : Fin 3) ≠ 0 by decide +kernel), complex_mem_image_iff]
            using (fun h => hp.2 (Or.inl h) : p ∉ ball (c 1) (r 1))
        · change includeComplex p ∉ interior (roundCap c r 2)
          simpa only [interior_roundCap c r hr,
            if_neg (show (2 : Fin 3) ≠ 0 by decide +kernel), complex_mem_image_iff]
            using (fun h => hp.2 (Or.inr h) : p ∉ ball (c 2) (r 2))
    rw [complex_mem_image_iff]
    simpa only [mem_compl_iff, mem_iUnion, not_exists] using he

/-- The other two caps lie strictly inside the outer circle. -/
theorem hole_inside_outer {c : Fin 3 → ℂ} {r : Fin 3 → ℝ}
    (hd : Pairwise (fun i j => Disjoint (roundCap c r i) (roundCap c r j)))
    {i : Fin 3} (hi : i ≠ 0) : closedBall (c i) (r i) ⊆ ball (c 0) (r 0) := by
  intro p hp
  have hcaps : Disjoint (roundCap c r i) (roundCap c r 0) := hd hi
  have hd' : Disjoint (includeComplex '' closedBall (c i) (r i))
      (includeComplex '' ball (c 0) (r 0))ᶜ := by
    simpa only [roundCap, if_neg hi, if_pos (show (0 : Fin 3) = 0 from rfl), if_true] using hcaps
  by_contra hn
  exact Set.disjoint_left.mp hd' (mem_image_of_mem _ hp) (fun h => hn (complex_mem_image_iff.mp h))

end Bolza.HyperellipticQuotientEdgeCapRoundCapInterior
