/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorSquareWord

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorSquareRim

open Set Topology
open HyperellipticQuotientG9SeparatorTorusArcs HyperellipticQuotientG9SeparatorTorusPieces
open HyperellipticQuotientG9SeparatorSquareWord

private theorem closure_far_image :
    closure (far '' Ioo (0 : unitInterval) 1) = range far := by
  apply Subset.antisymm
  · exact closure_minimal (image_subset_range _ _) (isCompact_range far_continuous).isClosed
  · have h : closure (Ioo (0 : unitInterval) 1) = univ := by
      rw [closure_Ioo zero_ne_one]
      exact Icc_bot_top
    rw [← image_univ, ← h]
    exact image_closure_subset_closure_image far_continuous

private theorem far_mem_near (t : unitInterval) :
    far t ∈ range near ↔ t = 0 ∨ t = 1 := by
  constructor
  · rintro ⟨s, hs⟩
    exact ((far_eq_near t s).mp hs.symm).2
  · intro h
    exact ⟨t, ((far_eq_near t t).mpr ⟨rfl, h⟩).symm⟩

/-- The frontier in the product torus is the part of the closed far
square where at least one semicircle parameter is an endpoint. -/
theorem frontier_squareTorus :
    frontier squareTorus = squareTorus ∩ (range far ×ˢ range far) := by
  have hc : IsClosed (range near) := (isCompact_range near_continuous).isClosed
  have hs : IsClosed squareTorus :=
    (hc.preimage continuous_fst).union (hc.preimage continuous_snd)
  rw [frontier_eq_closure_inter_closure, hs.closure_eq, complement_squareTorus]
  change squareTorus ∩ closure
    ((far '' Ioo (0 : unitInterval) 1) ×ˢ (far '' Ioo (0 : unitInterval) 1)) = _
  rw [closure_prod_eq, closure_far_image]

/-- The commutator homotopy starts on the actual frontier of the
square torus in the ambient product of circles. -/
theorem rectangleLoop_range_frontier :
    range (fun t => (rectangleLoop 0 t).val) = frontier squareTorus := by
  rw [frontier_squareTorus]
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    refine ⟨(rectangleLoop 0 t).property, ?_⟩
    change (rectangleLoop 0 t).val ∈ range far ×ˢ range far
    rw [rectangleLoop_zero t]
    exact ⟨mem_range_self _, mem_range_self _⟩
  · rintro p ⟨hp, ⟨⟨x, hx⟩, ⟨y, hy⟩⟩⟩
    have hr : (x,y) ∈ range walk := by
      have hv : far x ∈ range near ∨ far y ∈ range near := by
        have h : p.1 ∈ range near ∨ p.2 ∈ range near := hp
        rw [hx, hy]
        exact h
      rw [walk_range]
      exact hv.elim (fun h => ((far_mem_near x).mp h).elim Or.inl (fun h => Or.inr (Or.inl h)))
        (fun h => Or.inr (Or.inr ((far_mem_near y).mp h)))
    obtain ⟨t, ht⟩ := hr
    refine ⟨t, ?_⟩
    change (rectangleLoop 0 t).val = p
    rw [rectangleLoop_zero, ht]
    exact Prod.ext hx hy

end Bolza.HyperellipticQuotientG9SeparatorSquareRim
