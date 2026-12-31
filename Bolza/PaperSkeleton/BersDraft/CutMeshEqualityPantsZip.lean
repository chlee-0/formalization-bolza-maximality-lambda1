/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsForest

public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsZip

open Set Topology CutMeshBase CutMeshCellRealization CutMeshDualTree
open CutMeshEqualityPantsDisk CutMeshEqualityPantsForest

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}
variable {removed : Finset (Fin e)}

/-- The second sewing uses the retained nonboundary labels and the two
original side parameters measured on their common edge. -/
@[expose] def forestIdentification (R : CellRealization K M) (removed : Finset (Fin e)) :
    TreeCut R removed → TreeCut R removed → Prop :=
  fun x y => ∃ (p q : Fin f × Fin 3) (t : EdgeDomain),
    M.faceEdge p.1 p.2 ∈ forestEdges M removed ∧ M.faceEdge p.1 p.2 = M.faceEdge q.1 q.2 ∧
      x = cutSide R removed p t ∧ y = cutSide R removed q t

abbrev ForestZip (R : CellRealization K M) (removed : Finset (Fin e)) :=
  Quot (forestIdentification R removed)

private abbrev AllSewn (R : CellRealization K M) :=
  TreeCut R (Finset.univ \ M.boundaryEdges)

private def toAllSewnCut (R : CellRealization K M) (D : DualTree M Finset.univ removed) :
    TreeCut R removed → AllSewn R :=
  Quot.lift (Quot.mk _) (by
    intro x y h
    obtain ⟨p, q, t, ha, he, hx, hy⟩ := h
    exact Quot.sound (r := sideIdentification R (Finset.univ \ M.boundaryEdges))
      ⟨p, q, t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, D.not_boundary _ ha⟩,
        he, hx, hy⟩)

private theorem toAllSewnCut_eq (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (x y : TreeCut R removed) (h : forestIdentification R removed x y) :
    toAllSewnCut R D x = toAllSewnCut R D y := by
  obtain ⟨p, q, t, ha, he, rfl, rfl⟩ := h
  change Quot.mk (sideIdentification R (Finset.univ \ M.boundaryEdges)) (slotPoint R p t) =
    Quot.mk (sideIdentification R (Finset.univ \ M.boundaryEdges)) (slotPoint R q t)
  exact Quot.sound ⟨p, q, t, Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _, (mem_forestEdges.mp ha).2⟩, he, rfl, rfl⟩

private def toAllSewn (R : CellRealization K M) (D : DualTree M Finset.univ removed) :
    ForestZip R removed → AllSewn R :=
  Quot.lift (toAllSewnCut R D) (toAllSewnCut_eq R D)

private def toZip (R : CellRealization K M) (removed : Finset (Fin e)) :
    AllSewn R → ForestZip R removed :=
  Quot.lift (fun p => Quot.mk _ (Quot.mk _ p)) (by
    intro x y h
    obtain ⟨p, q, t, ha, he, rfl, rfl⟩ := h
    by_cases hm : M.faceEdge p.1 p.2 ∈ removed
    · exact congrArg (Quot.mk (forestIdentification R removed))
        (Quot.sound (r := sideIdentification R removed) ⟨p, q, t, hm, he, rfl, rfl⟩)
    · exact Quot.sound (r := forestIdentification R removed) ⟨p, q, t, mem_forestEdges.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hm⟩, (Finset.mem_sdiff.mp ha).2⟩,
        he, rfl, rfl⟩)

/-- The two stages of the side sewing identify exactly the same points as
sewing all interior labels at once. -/
def forestZip_homeomorph (R : CellRealization K M) (D : DualTree M Finset.univ removed) :
    ForestZip R removed ≃ₜ TreeCut R (Finset.univ \ M.boundaryEdges) where
  toFun := toAllSewn R D
  invFun := toZip R removed
  left_inv := by
    intro x
    refine Quot.inductionOn x ?_
    intro z
    exact Quot.inductionOn z (fun _ => rfl)
  right_inv := by
    intro x
    exact Quot.inductionOn x (fun _ => rfl)
  continuous_toFun := continuous_quot_lift _ (continuous_quot_lift _ continuous_quot_mk)
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_quot_mk)

theorem forestZip_homeomorph_mk (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (p : FacePoints f) :
    forestZip_homeomorph R D
        (Quot.mk (forestIdentification R removed) (Quot.mk (sideIdentification R removed) p)) =
      Quot.mk (sideIdentification R (Finset.univ \ M.boundaryEdges)) p := by
  rfl

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsZip
