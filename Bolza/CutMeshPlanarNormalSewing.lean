/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalRim
public import Bolza.CutMeshPlanarNormalCuffTrace

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalSewing

open Set Metric Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshSideData
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment
open PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedTransport
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsZip
open PaperSkeleton.BersDraft.CutMeshEqualityPantsForestCuffs
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder PaperSkeleton.BersDraft.CutTopologyCutCore
open PaperSkeleton.BersDraft.CutTopologyCWInputs
open CutMeshPlanarNormalRim CutMeshPlanarNormalCuffTrace

/-- Impose a relation on the boundary points of a closed disk. -/
def diskPair (r : Rim → Rim → Prop) (x y : Disk) : Prop :=
  ∃ a b : Rim, rimPoint a = x ∧ rimPoint b = y ∧ r a b

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

def rimPair (R : CellRealization K M) (removed : Finset (Fin e))
    (E : TreeCut R removed ≃ₜ Disk) (a b : Rim) : Prop :=
  forestIdentification R removed (E.symm (rimPoint a)) (E.symm (rimPoint b))

theorem diskPair_iff (R : CellRealization K M) (removed : Finset (Fin e))
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x ∈ retainedRim R removed, (E x).val ∈ sphere (0 : Plane) 1)
    (x y : TreeCut R removed) :
    diskPair (rimPair R removed E) (E x) (E y) ↔ forestIdentification R removed x y := by
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    simpa only [rimPair, ha, hb, E.symm_apply_apply] using h
  · intro h
    obtain ⟨hx, hy⟩ := forest_pair_on_rim R removed h
    refine ⟨⟨(E x).val, hE x hx⟩, ⟨(E y).val, hE y hy⟩, Subtype.ext rfl, Subtype.ext rfl, ?_⟩
    change forestIdentification R removed (E.symm (E x)) (E.symm (E y))
    simpa only [E.symm_apply_apply] using h

/-- Transport a sewing along a homeomorphism that matches its generators. -/
def quotientHomeomorph {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
    {r : α → α → Prop} {s : β → β → Prop} (E : α ≃ₜ β)
    (hm : ∀ x y, s (E x) (E y) ↔ r x y) : Quot r ≃ₜ Quot s where
  toFun := Quot.lift (fun x => Quot.mk s (E x)) (fun x y h => Quot.sound ((hm x y).mpr h))
  invFun := Quot.lift (fun x => Quot.mk r (E.symm x)) (by
    intro x y h
    apply Quot.sound
    apply (hm _ _).mp
    simpa only [E.apply_symm_apply] using h)
  left_inv x := Quot.inductionOn x fun z => by
    change Quot.mk r (E.symm (E z)) = Quot.mk r z
    rw [E.symm_apply_apply]
  right_inv x := Quot.inductionOn x fun z => by
    change Quot.mk s (E (E.symm z)) = Quot.mk s z
    rw [E.apply_symm_apply]
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp E.continuous)
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp E.symm.continuous)

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
variable {C : CutCore A} {k : Fin C.count} {P : PieceCW C k}

/-- Move the actual forest quotient onto the round disk and keep each cuff
as the projection of its original labelled side arcs. -/
theorem exists_rim_sewing_of_upstream (T : SideMeshData C k P) (removed : Finset (Fin T.e))
    (hd : MarkedDisk T.cells removed) :
    ∃ E : TreeCut T.cells removed ≃ₜ Disk,
      (∀ x : TreeCut T.cells removed, (E x).val ∈ sphere (0 : Plane) 1 ↔
        x ∈ retainedRim T.cells removed) ∧
      ∃ H : ForestZip T.cells removed ≃ₜ Quot (diskPair (rimPair T.cells removed E)),
        (∀ x, H (Quot.mk (forestIdentification T.cells removed) x) =
          Quot.mk (diskPair (rimPair T.cells removed E)) (E x)) ∧
        ∀ i, H '' zippedCuff T removed i =
          (fun x => Quot.mk (diskPair (rimPair T.cells removed E)) (E x)) '' cutCuff T removed i := by
  obtain ⟨E, hE⟩ := hd
  let H := quotientHomeomorph E (diskPair_iff T.cells removed E
    (fun x hx => (hE x).mpr hx))
  refine ⟨E, hE, H, fun _ => rfl, fun i => ?_⟩
  rw [← image_cutCuff T removed i, image_image] <;> rfl

end Bolza.CutMeshPlanarNormalSewing
