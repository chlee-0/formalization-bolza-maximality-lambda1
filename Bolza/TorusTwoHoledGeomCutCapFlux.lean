/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledGeomCutCapDarts
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomCutCapFlux

open scoped BigOperators
open PaperSkeleton.BersDraft.CutMeshBase
open TorusTwoHoledCutCappedParity TorusTwoHoledCutOrientedSlots
open TorusTwoHoledGeomCutCapDarts

variable {v e f b : ℕ} {M : SurfaceMesh v e f b}

private def triangleMark (O : OrientedSlots M) (u : Fin v → ℤ) (p : Fin e × Bool) : ℤ :=
  match O.slot p with
  | .inl _ => u (tail O p)
  | .inr _ => 0

private def triangleFlow (O : OrientedSlots M) (u : Fin v → ℤ) (p : Fin e × Bool) : ℤ :=
  triangleMark O u (faceNext O p) - triangleMark O u p

private theorem flow_triangle (O : OrientedSlots M) (u : Fin v → ℤ) {p : Fin e × Bool}
    {q : Fin f × Fin 3} (hq : O.slot p = Sum.inl q) :
    triangleFlow O u p = u (head O p) - u (tail O p) := by
  rcases q with ⟨q,i⟩
  have hn := next_slot O p
  rw [hq] at hn
  simp only [triangleFlow, triangleMark, hq, hn, head]

private theorem flow_cap (O : OrientedSlots M) (u : Fin v → ℤ) (w : CapSides M) :
    triangleFlow O u (rimDart O w) = 0 := by
  rcases w with ⟨q,i⟩
  have hn := next_slot O (rimDart O ⟨q,i⟩)
  rw [rimDart_slot] at hn
  simp only [triangleFlow, triangleMark, rimDart_slot, hn, sub_self]

private theorem total_flow (O : OrientedSlots M) (u : Fin v → ℤ) :
    (∑ p, triangleFlow O u p) = 0 := by
  simp only [triangleFlow, Finset.sum_sub_distrib, Equiv.sum_comp, sub_self]

private theorem sum_edge_pair (F : Fin e × Bool → ℤ) (p : Fin e × Bool) :
    (∑ d : Bool, F (p.1, d)) = F p + F (edgeReversal e p) := by
  rcases p with ⟨a,d⟩
  cases d <;> simp [Fintype.sum_bool, edgeReversal, add_comm]

private theorem sum_interior (O : OrientedSlots M) (u : Fin v → ℤ)
    (hrev : ∀ p : Fin e × Bool, p.1 ∉ M.boundaryEdges → tail O (edgeReversal e p) = head O p)
    {a : Fin e} (ha : a ∉ M.boundaryEdges) :
    (∑ d : Bool, triangleFlow O u (a, d)) = 0 := by
  let p : Fin e × Bool := (a, false)
  have h₁ : p.1 ∉ M.boundaryEdges := ha
  have h₂ : (edgeReversal e p).1 ∉ M.boundaryEdges := ha
  obtain ⟨q, hq⟩ := interior_dart_triangle O p h₁
  obtain ⟨r, hr⟩ := interior_dart_triangle O (edgeReversal e p) h₂
  have hP := hrev p h₁
  have hR := hrev (edgeReversal e p) h₂
  rw [edgeReversal_sq_apply] at hR
  change (∑ d : Bool, triangleFlow O u (p.1, d)) = 0
  rw [sum_edge_pair (triangleFlow O u) p, flow_triangle O u hq, flow_triangle O u hr, ← hP, ← hR,
    sub_add_sub_cancel, sub_self]

private theorem sum_boundary (O : OrientedSlots M) (u : Fin v → ℤ) (w : CapSides M) :
    (∑ d : Bool, triangleFlow O u (capEdge w, d)) =
      u (head O (bankDart O w)) - u (tail O (bankDart O w)) := by
  let p := rimDart O w
  obtain ⟨q, hq⟩ := bankDart_triangle O w
  rw [← rimDart_edge O w]
  change (∑ d : Bool, triangleFlow O u (p.1, d)) = _
  rw [sum_edge_pair (triangleFlow O u) p, flow_cap, zero_add]
  exact flow_triangle O u hq

/-- Oriented triangles give a conservation law on the actual rims.
At an interior label the two summands cancel. A boundary label
contributes the difference of the potentials at its triangle endpoints. -/
theorem cap_flow_balance (O : OrientedSlots M) (u : Fin v → ℤ)
    (hrev : ∀ p : Fin e × Bool, p.1 ∉ M.boundaryEdges → tail O (edgeReversal e p) = head O p) :
    (∑ w : CapSides M, (u (head O (bankDart O w)) - u (tail O (bankDart O w)))) = 0 := by
  classical
  let W (w : CapSides M) := u (head O (bankDart O w)) - u (tail O (bankDart O w))
  let label (w : CapSides M) : Fin e := capEdge w
  have hsum : (∑ a : Fin e, ∑ p ∈ Finset.univ.filter (fun w : CapSides M => label w = a), W p) =
      ∑ p, W p :=
    Finset.sum_fiberwise_of_maps_to (g := label) (fun w _ => Finset.mem_univ (label w)) W
  change (∑ w, W w) = 0
  rw [← hsum]
  calc
    _ = ∑ a : Fin e, ∑ d : Bool, triangleFlow O u (a, d) := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a ∈ M.boundaryEdges
      · obtain ⟨q, j, hj⟩ := (M.boundaryCover a).mp ha
        let w : CapSides M := ⟨q,j⟩
        have hw : label w = a := hj
        have hsingle : Finset.univ.filter (fun p => label p = a) = {w} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => capEdge_injective M (h.trans hw.symm), fun h => h.symm ▸ hw⟩
        rw [hsingle, Finset.sum_singleton, ← hw]
        exact (sum_boundary O u w).symm
      · have hempty : Finset.univ.filter (fun p : CapSides M => label p = a) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro p hp
          exact ha ((M.boundaryCover a).mpr ⟨p.1, p.2, (Finset.mem_filter.mp hp).2⟩)
        rw [hempty, Finset.sum_empty, sum_interior O u hrev ha]
    _ = ∑ p, triangleFlow O u p := (Fintype.sum_prod_type _).symm
    _ = 0 := total_flow O u

end Bolza.TorusTwoHoledGeomCutCapFlux
