/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutOrientedSlots
import Bolza.CutMeshPlanarNormalCuffIndex
import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomCutCapDarts

open Set
open PaperSkeleton.BersDraft.CutMeshBase
open TorusTwoHoledCutCappedParity TorusTwoHoledCutOrientedSlots
open CutMeshPlanarNormalCuffIndex (cuffIndexEdge_injective cuffIndexEdge_ends)

variable {v e f b : ℕ} {M : SurfaceMesh v e f b}

abbrev CapSides (M : SurfaceMesh v e f b) :=
  Σ j : Fin b, Fin ((M.cycle j).length + 1)

def capEdge (w : CapSides M) : Fin e := (M.cycle w.1).edge w.2

def rimDart (O : OrientedSlots M) (w : CapSides M) : Fin e × Bool :=
  O.slot.symm (Sum.inr w)

def bankDart (O : OrientedSlots M) (w : CapSides M) : Fin e × Bool :=
  edgeReversal e (rimDart O w)

theorem rimDart_slot (O : OrientedSlots M) (w : CapSides M) :
    O.slot (rimDart O w) = Sum.inr w := O.slot.apply_symm_apply _

theorem rimDart_edge (O : OrientedSlots M) (w : CapSides M) :
    (rimDart O w).1 = capEdge w := by
  have h := O.slotEdge (rimDart O w)
  rw [rimDart_slot] at h
  exact h

theorem capEdge_injective (M : SurfaceMesh v e f b) :
    Function.Injective (capEdge (M := M)) := cuffIndexEdge_injective M

theorem edgeReversal_ne (p : Fin e × Bool) : edgeReversal e p ≠ p := by
  rcases p with ⟨a,d⟩
  intro h
  have hd : (!d) = d := congrArg Prod.snd h
  cases d <;> cases hd

theorem edgeReversal_sq_apply (p : Fin e × Bool) :
    edgeReversal e (edgeReversal e p) = p := by
  rcases p with ⟨a,d⟩
  cases d <;> rfl

/-- Each cap has exactly one triangle on the other dart of each rim edge. -/
theorem bankDart_triangle (O : OrientedSlots M) (w : CapSides M) :
    ∃ p : Fin f × Fin 3, O.slot (bankDart O w) = Sum.inl p := by
  cases hs : O.slot (bankDart O w) with
  | inl p => exact ⟨p, rfl⟩
  | inr p =>
    have he := O.slotEdge (bankDart O w)
    rw [hs] at he
    have h : (rimDart O w).1 = capEdge p := he
    have hw : w = p := capEdge_injective M ((rimDart_edge O w).symm.trans h)
    have hslots : O.slot (bankDart O w) = O.slot (rimDart O w) := by
      rw [hs, rimDart_slot, hw]
    have hEq := O.slot.injective hslots
    exact (edgeReversal_ne (rimDart O w) hEq).elim

theorem interior_dart_triangle (O : OrientedSlots M) (p : Fin e × Bool)
    (hp : p.1 ∉ M.boundaryEdges) : ∃ q : Fin f × Fin 3, O.slot p = Sum.inl q := by
  cases hs : O.slot p with
  | inl q => exact ⟨q, rfl⟩
  | inr w =>
    have h := O.slotEdge p
    rw [hs] at h
    exact (hp ((M.boundaryCover p.1).mpr ⟨w.1, w.2, h.symm⟩)).elim

def head (O : OrientedSlots M) (p : Fin e × Bool) : Fin v := tail O (faceNext O p)

theorem tail_triangle (O : OrientedSlots M) {p : Fin e × Bool} {q : Fin f × Fin 3}
    (hp : O.slot p = Sum.inl q) :
    tail O p = M.corner q.1 (if O.facePositive q.1 then q.2 else q.2 + 1) := by
  rcases q with ⟨q,i⟩
  simp only [tail, hp]

theorem tail_cap (O : OrientedSlots M) {p : Fin e × Bool} {w : CapSides M}
    (hp : O.slot p = Sum.inr w) :
    tail O p = (M.cycle w.1).vertex (if O.capPositive w.1 then w.2 else w.2 + 1) := by
  rcases w with ⟨q,i⟩
  simp only [tail, hp]

theorem head_triangle (O : OrientedSlots M) {p : Fin e × Bool} {q : Fin f × Fin 3}
    (hp : O.slot p = Sum.inl q) :
    head O p = M.corner q.1 (if O.facePositive q.1 then q.2 + 1 else q.2) := by
  rcases q with ⟨q,i⟩
  have hn := next_slot O p
  rw [hp] at hn
  cases h : O.facePositive q <;> simp [head, tail, hn, h, sub_add_cancel]

theorem head_cap (O : OrientedSlots M) {p : Fin e × Bool} {w : CapSides M}
    (hp : O.slot p = Sum.inr w) :
    head O p = (M.cycle w.1).vertex (if O.capPositive w.1 then w.2 + 1 else w.2) := by
  rcases w with ⟨q,i⟩
  have hn := next_slot O p
  rw [hp] at hn
  cases h : O.capPositive q <;> simp [head, tail, hn, h, sub_add_cancel]

theorem cap_edge_ends (w : CapSides M) :
    M.ends (capEdge w) = s((M.cycle w.1).vertex w.2, (M.cycle w.1).vertex (w.2 + 1)) := by
  have he := cuffIndexEdge_ends M w
  change M.ends (capEdge w) =
    s((M.cycle w.1).vertex w.2, (M.cycle w.1).vertex (finRotate ((M.cycle w.1).length + 1) w.2)) at he
  rwa [finRotate_apply] at he

theorem dart_ends (O : OrientedSlots M) (p : Fin e × Bool) :
    M.ends p.1 = s(tail O p, head O p) := by
  have he := O.slotEdge p
  cases hs : O.slot p with
  | inl q =>
    rw [hs] at he
    rw [he, M.faceJoins, head_triangle O hs, tail_triangle O hs]
    cases h : O.facePositive q.1
    · simpa only [h, Bool.false_eq_true, if_false] using
        (Sym2.eq_swap (a := M.corner q.1 q.2) (b := M.corner q.1 (q.2 + 1)))
    · simp [h]
  | inr w =>
    rw [hs] at he
    change p.1 = capEdge w at he
    rw [he, cap_edge_ends, head_cap O hs, tail_cap O hs]
    cases h : O.capPositive w.1
    · simpa only [h, Bool.false_eq_true, if_false] using
        (Sym2.eq_swap (a := (M.cycle w.1).vertex w.2) (b := (M.cycle w.1).vertex (w.2 + 1)))
    · simp [h]

end Bolza.TorusTwoHoledGeomCutCapDarts
