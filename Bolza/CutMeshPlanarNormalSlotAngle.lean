/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalRimEndpoints
public import Bolza.CutMeshPlanarNormalForestWindows
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalSlotAngle

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedTransport
open PaperSkeleton.BersDraft.CutMeshEqualityPantsTreeMarks
open CutMeshPlanarNormalRim CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalRimEndpoints
open CutMeshPlanarNormalBridgeParameters CutMeshPlanarNormalForestWindows
open CutMeshPlanarNormalMarkedCircle CutMeshPlanarNormalCircleChords

local notation "edgeMidpoint" => CutMeshPlanarNormalBridgeParameters.midpoint

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

/-- The angular coordinate of an actual slot in its common edge parameter. -/
def slotAngle (R : CellRealization K M) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p : RetainedSlot M removed) (t : EdgeDomain) : UnitAddCircle :=
  toCircle R E hE (cutSide R removed p.val t) ⟨p.val, p.property, t, rfl⟩

theorem fromCircle_slotAngle (R : CellRealization K M) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p : RetainedSlot M removed) (t : EdgeDomain) :
    fromCircle R E (slotAngle R E hE p t) = cutSide R removed p.val t :=
  fromCircle_toCircle R E hE _ _

theorem roundPoint_slotAngle (R : CellRealization K M) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p : RetainedSlot M removed) (t : EdgeDomain) :
    roundPoint (slotAngle R E hE p t) = roundSlot R E hE p t := rfl

/-- A midpoint on one slot can be met by another slot only at the identical
slot occurrence and parameter. -/
theorem cutSide_eq_midpoint_iff (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (p q : RetainedSlot M removed) (t : EdgeDomain) :
    cutSide R removed p.val t = cutSide R removed q.val edgeMidpoint ↔ p = q ∧ t = edgeMidpoint := by
  constructor
  · intro h
    let u := edgeInterval edgeMidpoint
    have hu₀ : u ≠ 0 := by
      intro hu
      have ht := congrArg (fun s : unitInterval => s.val) hu
      change (edgeInterval edgeMidpoint).val = 0 at ht
      rw [midpoint_coordinate] at ht
      norm_num at ht
    have hu₁ : u ≠ 1 := by
      intro hu
      have ht := congrArg (fun s : unitInterval => s.val) hu
      change (edgeInterval edgeMidpoint).val = 1 at ht
      rw [midpoint_coordinate] at ht
      norm_num at ht
    have he : cutSide R removed q.val (edgeInterval.symm u) = cutSide R removed p.val t := by
      change cutSide R removed q.val (edgeInterval.symm (edgeInterval edgeMidpoint)) = _
      rw [edgeInterval.symm_apply_apply]
      exact h.symm
    have hpq : p = q := Subtype.ext (cutSide_open_disjoint R q.property hu₀ hu₁ t he).symm
    subst q
    exact ⟨rfl, (cutSide_closedEmbedding R D p.val).injective h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem rimSlot_eq_iff_cutSide_eq (R : CellRealization K M) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p q : RetainedSlot M removed) (s t : EdgeDomain) :
    rimSlot R E hE p s = rimSlot R E hE q t ↔
      cutSide R removed p.val s = cutSide R removed q.val t := by
  constructor
  · intro h
    exact E.injective (Subtype.ext (congrArg (fun z : Rim => z.val) h))
  · intro h
    exact Subtype.ext (congrArg (fun z : TreeCut R removed => (E z).val) h)

end Bolza.CutMeshPlanarNormalSlotAngle
