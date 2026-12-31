/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalSlots
public import Bolza.CutMeshPlanarNormalBridgeRim
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsZip
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsForestClassSound

open Set Topology CutMeshBase CutMeshCellRealization CutMeshEqualityPantsDisk
open CutMeshEqualityPantsEdgeInterval CutMeshEqualityPantsForest CutMeshEqualityPantsZip
open CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalSlots

variable {Y Z : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

private theorem paired_slots_exhaust {i : Fin e} (hi : i ∈ forestEdges M removed)
    (left right : RetainedSlot M removed) (hne : left ≠ right)
    (hl : slotLabel left = i) (hr : slotLabel right = i)
    (w : Fin f × Fin 3) (hw : M.faceEdge w.1 w.2 = i) :
    w = left.val ∨ w = right.val := by
  obtain ⟨p, q, _, h⟩ := exists_pair_slots hi
  rcases (h left.val).mp hl with hp | hq
  · have hq' := ((h right.val).mp hr).resolve_left (fun h' => hne (Subtype.ext (hp.trans h'.symm)))
    exact ((h w).mp hw).imp (fun h' => h'.trans hp.symm) (fun h' => h'.trans hq'.symm)
  · have hp' := ((h right.val).mp hr).resolve_right (fun h' => hne (Subtype.ext (hq.trans h'.symm)))
    exact ((h w).mp hw).elim (fun h' => Or.inr (h'.trans hp'.symm))
      (fun h' => Or.inl (h'.trans hq.symm))

/-- The checked closed-slot equalities suffice on all original forest
classes. This uses the actual two retained occurrences of each label. -/
theorem forest_class_eq_implies_map_eq (R : CellRealization K M)
    (left right : {i : Fin e // i ∈ forestEdges M removed} → RetainedSlot M removed)
    (hpair : ∀ i, left i ≠ right i ∧ slotLabel (left i) = i.val ∧ slotLabel (right i) = i.val)
    (P : TreeCut R removed → Z)
    (hslot : ∀ i (t : unitInterval),
      P (cutSide R removed (left i).val (edgeInterval.symm t)) =
        P (cutSide R removed (right i).val (edgeInterval.symm t)))
    {x y : TreeCut R removed}
    (he : Quot.mk (forestIdentification R removed) x = Quot.mk (forestIdentification R removed) y) :
    P x = P y := by
  have hrespect (u w : TreeCut R removed) (huw : forestIdentification R removed u w) :
      P u = P w := by
    obtain ⟨p, q, t, hp, heq, rfl, rfl⟩ := huw
    let i : {i : Fin e // i ∈ forestEdges M removed} := ⟨M.faceEdge p.1 p.2, hp⟩
    obtain ⟨hne, hl, hr⟩ := hpair i
    have hp' := paired_slots_exhaust hp (left i) (right i) hne hl hr p rfl
    have hq' := paired_slots_exhaust hp (left i) (right i) hne hl hr q heq.symm
    have hs := hslot i (edgeInterval t)
    rw [edgeInterval.symm_apply_apply] at hs
    rcases hp' with hp' | hp' <;> rcases hq' with hq' | hq' <;> rw [hp', hq']
    · exact hs
    · exact hs.symm
  exact congrArg (Quot.lift P hrespect) he

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsForestClassSound
