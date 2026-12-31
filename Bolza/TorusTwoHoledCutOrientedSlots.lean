/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutCappedParity
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Logic.Equiv.Sum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutOrientedSlots

open PaperSkeleton.BersDraft.CutMeshBase
open TorusTwoHoledCutCappedParity

/-- Label the two darts of each edge by the actual triangle and cap sides.
The orientation of each triangle and cap selects an order on its rim. -/
structure OrientedSlots {v e f b : ℕ} (M : SurfaceMesh v e f b) where
  slot : (Fin e × Bool) ≃ CappedSlots M
  slotEdge : ∀ p, p.1 = match slot p with
    | Sum.inl q => M.faceEdge q.1 q.2
    | Sum.inr q => (M.cycle q.1).edge q.2
  facePositive : Fin f → Bool
  capPositive : Fin b → Bool

def signedStep (n : ℕ) (positive : Bool) : Equiv.Perm (Fin n) :=
  if positive then finRotate n else (finRotate n).symm

theorem signedStep_apply {n : ℕ} [NeZero n] (positive : Bool) (i : Fin n) :
    signedStep n positive i = if positive then i + 1 else i - 1 := by
  cases positive <;> simp [signedStep, finRotate_apply, finRotate_symm_apply]

variable {v e f b : ℕ} {M : SurfaceMesh v e f b}

def triangleStep (O : OrientedSlots M) : Equiv.Perm (Fin f × Fin 3) where
  toFun p := (p.1, signedStep 3 (O.facePositive p.1) p.2)
  invFun p := (p.1, (signedStep 3 (O.facePositive p.1)).symm p.2)
  left_inv p := Prod.ext rfl (Equiv.symm_apply_apply _ p.2)
  right_inv p := Prod.ext rfl (Equiv.apply_symm_apply _ p.2)

/-- One boundary step in the disjoint union of triangle sides and cap sides. -/
def slotStep (O : OrientedSlots M) : Equiv.Perm (CappedSlots M) :=
  Equiv.sumCongr (triangleStep O)
    (Equiv.sigmaCongrRight fun i => signedStep ((M.cycle i).length + 1) (O.capPositive i))

/-- Transport the literal step around each face or cap to the edge darts. -/
def faceNext (O : OrientedSlots M) : Equiv.Perm (Fin e × Bool) :=
  O.slot.symm.permCongr (slotStep O)

theorem slot_faceNext (O : OrientedSlots M) (p : Fin e × Bool) :
    O.slot (faceNext O p) = slotStep O (O.slot p) := by
  change O.slot (O.slot.symm (slotStep O (O.slot p))) = _
  exact O.slot.apply_symm_apply _

theorem next_slot (O : OrientedSlots M) (p : Fin e × Bool) :
    O.slot (faceNext O p) = match O.slot p with
    | Sum.inl ⟨q, i⟩ => Sum.inl (q, if O.facePositive q then i + 1 else i - 1)
    | Sum.inr ⟨q, i⟩ => Sum.inr ⟨q, if O.capPositive q then i + 1 else i - 1⟩ := by
  rw [slot_faceNext]
  cases hs : O.slot p with
  | inl t =>
    rcases t with ⟨q, i⟩
    change (Sum.inl (q, signedStep 3 (O.facePositive q) i) : CappedSlots M) = _
    rw [signedStep_apply]
  | inr t =>
    rcases t with ⟨q, i⟩
    change (Sum.inr ⟨q, signedStep ((M.cycle q).length + 1) (O.capPositive q) i⟩ :
      CappedSlots M) = _
    rw [signedStep_apply]

/-- Initial vertex of a dart in the chosen face or cap orientation. -/
def tail (O : OrientedSlots M) (p : Fin e × Bool) : Fin v :=
  match O.slot p with
  | Sum.inl ⟨q, i⟩ => M.corner q (if O.facePositive q then i else i + 1)
  | Sum.inr ⟨q, i⟩ => (M.cycle q).vertex (if O.capPositive q then i else i + 1)

end Bolza.TorusTwoHoledCutOrientedSlots
