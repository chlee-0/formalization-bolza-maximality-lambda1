/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutOrientedSlots
import Bolza.TorusTwoHoledCutOrbitCount
import Bolza.TorusTwoHoledCutCycleTransport
import Mathlib.Data.Fintype.Sum
import Lean.Elab.Tactic.Omega

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutFaceOrbits

open PaperSkeleton.BersDraft.CutMeshBase
open TorusTwoHoledCutCappedParity TorusTwoHoledCutOrientedSlots
open TorusTwoHoledCutOrbitCount TorusTwoHoledCutCycleTransport

variable {v e f b : ℕ} {M : SurfaceMesh v e f b}

private theorem finRotate_sameCycle {n : ℕ} (i j : Fin n) :
    (finRotate n).SameCycle i j := by
  by_cases hn : 2 ≤ n
  · have hs : (finRotate n).supportFinset = Finset.univ := supportFinset_finRotate_of_le hn
    have hi : finRotate n i ≠ i :=
      Equiv.Perm.mem_supportFinset_iff.mp (by rw [hs]; exact Finset.mem_univ i)
    have hj : finRotate n j ≠ j :=
      Equiv.Perm.mem_supportFinset_iff.mp (by rw [hs]; exact Finset.mem_univ j)
    exact (isCycle_finRotate_of_le hn).sameCycle hi hj
  · have hi := i.isLt
    have hj := j.isLt
    have he : i = j := Fin.ext (by omega)
    exact he.sameCycle _

private theorem signedStep_sameCycle {n : ℕ} (s : Bool) (i j : Fin n) :
    (signedStep n s).SameCycle i j := by
  cases s
  · change ((finRotate n)⁻¹).SameCycle i j
    exact Equiv.Perm.sameCycle_inv.mpr (finRotate_sameCycle i j)
  · exact finRotate_sameCycle i j

private def faceLabel (s : CappedSlots M) : Fin f ⊕ Fin b :=
  match s with
  | Sum.inl p => Sum.inl p.1
  | Sum.inr p => Sum.inr p.1

private theorem faceLabel_step (O : OrientedSlots M) (p : CappedSlots M) :
    faceLabel (slotStep O p) = faceLabel p := by
  rcases p with ⟨q, i⟩ | ⟨q, i⟩ <;> rfl

private theorem sameCycle_triangle (O : OrientedSlots M) (q : Fin f) (i j : Fin 3) :
    (faceNext O).SameCycle (O.slot.symm (Sum.inl (q, i))) (O.slot.symm (Sum.inl (q, j))) := by
  refine sameCycle_map (g := fun k => O.slot.symm (Sum.inl (q, k))) ?_
    (signedStep_sameCycle (O.facePositive q) i j)
  intro k
  apply O.slot.injective
  simp only [slot_faceNext, Equiv.apply_symm_apply] <;> rfl

private theorem sameCycle_cap (O : OrientedSlots M) (q : Fin b)
    (i j : Fin ((M.cycle q).length + 1)) :
    (faceNext O).SameCycle (O.slot.symm (Sum.inr ⟨q, i⟩)) (O.slot.symm (Sum.inr ⟨q, j⟩)) := by
  refine sameCycle_map (g := fun k => O.slot.symm (Sum.inr ⟨q, k⟩)) ?_
    (signedStep_sameCycle (O.capPositive q) i j)
  intro k
  apply O.slot.injective
  simp only [slot_faceNext, Equiv.apply_symm_apply] <;> rfl

private theorem sameCycle_of_faceLabel (O : OrientedSlots M) (x y : CappedSlots M)
    (h : faceLabel x = faceLabel y) :
    (faceNext O).SameCycle (O.slot.symm x) (O.slot.symm y) := by
  rcases x with ⟨q, i⟩ | ⟨q, i⟩ <;> rcases y with ⟨r, j⟩ | ⟨r, j⟩
  · have he : q = r := Sum.inl.inj h
    subst r
    exact sameCycle_triangle O q i j
  · change (Sum.inl q : Fin f ⊕ Fin b) = Sum.inr r at h
    cases h
  · change (Sum.inr q : Fin f ⊕ Fin b) = Sum.inl r at h
    cases h
  · have he : q = r := Sum.inr.inj h
    subst r
    exact sameCycle_cap O q i j

/-- The canonical face successor has one orbit per triangle and one per cap.
This includes the caps with a single side. -/
theorem face_orbit_count (O : OrientedSlots M) : orbitCount (faceNext O) = f + b := by
  let label (p : Fin e × Bool) : Fin f ⊕ Fin b := faceLabel (O.slot p)
  have honto : Function.Surjective label := by
    intro l
    cases l with
    | inl q =>
      refine ⟨O.slot.symm (Sum.inl (q, 0)), ?_⟩
      simp only [label, Equiv.apply_symm_apply, faceLabel]
    | inr q =>
      refine ⟨O.slot.symm (Sum.inr ⟨q, 0⟩), ?_⟩
      simp only [label, Equiv.apply_symm_apply, faceLabel]
  have hfib (x y : Fin e × Bool) : (faceNext O).SameCycle x y ↔ label x = label y := by
    constructor
    · intro h
      apply label_eq_of_sameCycle ?_ h
      intro p
      change faceLabel (O.slot (faceNext O p)) = faceLabel (O.slot p)
      rw [slot_faceNext, faceLabel_step]
    · intro h
      simpa only [Equiv.symm_apply_apply] using
        sameCycle_of_faceLabel O (O.slot x) (O.slot y) h
  simpa using orbitCount_eq_card (faceNext O) label honto hfib

end Bolza.TorusTwoHoledCutFaceOrbits
