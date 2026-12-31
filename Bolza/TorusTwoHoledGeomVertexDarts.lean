/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledGeomCutCapDarts

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomVertexDarts

open PaperSkeleton.BersDraft.CutMeshBase
open TorusTwoHoledCutCappedParity TorusTwoHoledCutOrientedSlots
open TorusTwoHoledGeomCutCapDarts

variable {v e f b : ℕ} {M : SurfaceMesh v e f b}

def triangleDart (O : OrientedSlots M) (p : Fin f × Fin 3) : Fin e × Bool :=
  O.slot.symm (Sum.inl p)

theorem triangleDart_slot (O : OrientedSlots M) (p : Fin f × Fin 3) :
    O.slot (triangleDart O p) = Sum.inl p := O.slot.apply_symm_apply _

def firstCorner (O : OrientedSlots M) (p : Fin f × Fin 3) : Fin 3 :=
  if O.facePositive p.1 then p.2 else p.2 + 1

def lastCorner (O : OrientedSlots M) (p : Fin f × Fin 3) : Fin 3 :=
  if O.facePositive p.1 then p.2 + 1 else p.2

/-- The outgoing dart at this occurrence of a face corner. -/
def cornerDart (O : OrientedSlots M) (q : Fin f) (i : Fin 3) : Fin e × Bool :=
  triangleDart O (q, if O.facePositive q then i else i - 1)

theorem cornerDart_tail (O : OrientedSlots M) (q : Fin f) (i : Fin 3) :
    tail O (cornerDart O q i) = M.corner q i := by
  rw [cornerDart, tail_triangle O (triangleDart_slot _ _)]
  cases h : O.facePositive q <;> simp [h, sub_add_cancel]

theorem cornerDart_first (O : OrientedSlots M) (p : Fin f × Fin 3) :
    cornerDart O p.1 (firstCorner O p) = triangleDart O p := by
  rcases p with ⟨q,i⟩
  cases h : O.facePositive q <;> simp [cornerDart, firstCorner, h, add_sub_cancel_right]

theorem cornerDart_last (O : OrientedSlots M) (p : Fin f × Fin 3) :
    cornerDart O p.1 (lastCorner O p) = faceNext O (triangleDart O p) := by
  rcases p with ⟨q,i⟩
  apply O.slot.injective
  rw [next_slot, cornerDart, triangleDart_slot, triangleDart_slot]
  cases h : O.facePositive q <;> simp [lastCorner, h]

theorem vertexStep_sameCycle (O : OrientedSlots M) (p : Fin e × Bool) :
    (faceNext O * edgeReversal e).SameCycle p (faceNext O (edgeReversal e p)) := by
  exact ⟨1, by rw [zpow_one, Equiv.Perm.mul_apply]⟩

private theorem other_dart {p q : Fin e × Bool} (he : p.1 = q.1) (hne : p ≠ q) :
    edgeReversal e p = q := by
  rcases p with ⟨a,s⟩
  rcases q with ⟨b,t⟩
  change a = b at he
  subst b
  cases s <;> cases t <;> first | exact rfl | exact (hne rfl).elim

theorem paired_triangleDarts (O : OrientedSlots M) {p q : Fin f × Fin 3}
    (he : M.faceEdge p.1 p.2 = M.faceEdge q.1 q.2) (hn : p ≠ q) :
    edgeReversal e (triangleDart O p) = triangleDart O q := by
  have helab (r : Fin f × Fin 3) : (triangleDart O r).1 = M.faceEdge r.1 r.2 := by
    have h := O.slotEdge (triangleDart O r)
    rw [triangleDart_slot] at h
    exact h
  apply other_dart ((helab p).trans (he.trans (helab q).symm))
  intro h
  apply hn
  exact Sum.inl.inj ((triangleDart_slot O p).symm.trans ((congrArg O.slot h).trans (triangleDart_slot O q)))

/-- A cap dart moves to a triangle dart at its next vertex step.
Thus every vertex orbit includes a representative from a triangle. -/
theorem sameCycle_cornerDart (O : OrientedSlots M) (p : Fin e × Bool) :
    ∃ q i, (faceNext O * edgeReversal e).SameCycle p (cornerDart O q i) := by
  cases hp : O.slot p with
  | inl q =>
    refine ⟨q.1, firstCorner O q, ?_⟩
    have he : triangleDart O q = p := O.slot.injective ((triangleDart_slot O q).trans hp.symm)
    rw [cornerDart_first, he]
  | inr w =>
    have he : rimDart O w = p := O.slot.injective ((rimDart_slot O w).trans hp.symm)
    obtain ⟨q,hq⟩ := bankDart_triangle O w
    have hq' : triangleDart O q = bankDart O w := O.slot.injective ((triangleDart_slot O q).trans hq.symm)
    refine ⟨q.1, lastCorner O q, ?_⟩
    rw [cornerDart_last, hq', bankDart, he]
    exact vertexStep_sameCycle O p

end Bolza.TorusTwoHoledGeomVertexDarts
