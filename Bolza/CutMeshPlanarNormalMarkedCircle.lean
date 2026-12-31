/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBridgeRim
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRoundRim

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalMarkedCircle

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedTransport
open PaperSkeleton.BersDraft.CutMeshEqualityPantsRoundRim
open CutMeshPlanarNormalRim CutMeshPlanarNormalBridgeParameters CutMeshPlanarNormalBridgeRim

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

def toCircle (R : CellRealization K M) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (x : TreeCut R removed) (hx : x ∈ retainedRim R removed) : UnitAddCircle :=
  rimCircle ⟨(E x).val, (hE x).mpr hx⟩

def fromCircle (R : CellRealization K M) (E : TreeCut R removed ≃ₜ Disk)
    (z : UnitAddCircle) : TreeCut R removed :=
  E.symm (rimPoint (rimCircle.symm z))

theorem fromCircle_continuous (R : CellRealization K M) (E : TreeCut R removed ≃ₜ Disk) :
    Continuous (fromCircle R E) := by
  have h : Continuous rimPoint := continuous_subtypeVal.subtype_mk _
  exact E.symm.continuous.comp (h.comp rimCircle.symm.continuous)

theorem fromCircle_on_rim (R : CellRealization K M) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (z : UnitAddCircle) : fromCircle R E z ∈ retainedRim R removed := by
  apply (hE _).mp
  change (E (E.symm (rimPoint (rimCircle.symm z)))).val ∈ sphere (0 : Plane) 1
  rw [E.apply_symm_apply]
  exact (rimCircle.symm z).property

theorem fromCircle_toCircle (R : CellRealization K M) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (x : TreeCut R removed) (hx : x ∈ retainedRim R removed) :
    fromCircle R E (toCircle R E hE x hx) = x := by
  let z : Rim := ⟨(E x).val, (hE x).mpr hx⟩
  change E.symm (rimPoint (rimCircle.symm (rimCircle z))) = x
  have hz : rimPoint z = E x := Subtype.ext rfl
  rw [rimCircle.symm_apply_apply, hz, E.symm_apply_apply]

def circleMidpoint (R : CellRealization K M) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p : RetainedSlot M removed) : UnitAddCircle :=
  toCircle R E hE (cutSide R removed p.val midpoint) ⟨p.val, p.property, midpoint, rfl⟩

theorem fromCircle_midpoint (R : CellRealization K M) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p : RetainedSlot M removed) :
    fromCircle R E (circleMidpoint R E hE p) = cutSide R removed p.val midpoint :=
  fromCircle_toCircle R E hE _ ⟨p.val, p.property, midpoint, rfl⟩

end Bolza.CutMeshPlanarNormalMarkedCircle
