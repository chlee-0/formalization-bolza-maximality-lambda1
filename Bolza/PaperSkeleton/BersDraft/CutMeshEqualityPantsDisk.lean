/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshCellRealization

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk

open Set Topology Convexity CutMeshBase CutMeshCellRealization

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

abbrev FacePoints (f : ℕ) := Σ _ : Fin f, FaceDomain

/-- An occurrence of an edge, with its parameter measured on the common edge. -/
def slotPoint (R : CellRealization K M) (p : Fin f × Fin 3) (t : EdgeDomain) : FacePoints f :=
  ⟨p.1, StdSimplex.map (sideCorner p.2) ((R.edgeParameter p.1 p.2).symm t)⟩

/-- Glue only along the specified labels. Corners are identified here by the
endpoint pairs of those gluings, as opposed to identifying all matching corners. -/
def sideIdentification (R : CellRealization K M) (removed : Finset (Fin e)) :
    FacePoints f → FacePoints f → Prop :=
  fun x y => ∃ (p q : Fin f × Fin 3) (t : EdgeDomain),
    M.faceEdge p.1 p.2 ∈ removed ∧ M.faceEdge p.1 p.2 = M.faceEdge q.1 q.2 ∧
      x = slotPoint R p t ∧ y = slotPoint R q t

/-- The first stage of the sewing, before the forest edges are identified. -/
abbrev TreeCut (R : CellRealization K M) (removed : Finset (Fin e)) :=
  Quot (sideIdentification R removed)

def facePoint (R : CellRealization K M) (p : FacePoints f) : Y :=
  R.faceMap p.1 p.2

theorem facePoint_continuous (R : CellRealization K M) :
    Continuous (facePoint R) := by
  exact continuous_sigma_iff.mpr (fun p => (R.faceMap p).continuous)

theorem facePoint_slotPoint (R : CellRealization K M) (p : Fin f × Fin 3) (t : EdgeDomain) :
    facePoint R (slotPoint R p t) = R.edgeMap (M.faceEdge p.1 p.2) t := by
  change R.faceMap p.1 (StdSimplex.map (sideCorner p.2) ((R.edgeParameter p.1 p.2).symm t)) = _
  rw [R.faceSide, Homeomorph.apply_symm_apply]

theorem facePoint_eq_of_sideIdentification (R : CellRealization K M) (removed : Finset (Fin e))
    (x y : FacePoints f) (h : sideIdentification R removed x y) :
    facePoint R x = facePoint R y := by
  obtain ⟨p, q, t, _, he, rfl, rfl⟩ := h
  rw [facePoint_slotPoint, facePoint_slotPoint, he]

/-- The triangle maps agree on the selected edge pairs and descend to the cut. -/
def cutPoint (R : CellRealization K M) (removed : Finset (Fin e)) : C(TreeCut R removed, Y) where
  toFun := Quot.lift (facePoint R) (facePoint_eq_of_sideIdentification R removed)
  continuous_toFun := continuous_quot_lift _ (facePoint_continuous R)

theorem cutPoint_mk (R : CellRealization K M) (removed : Finset (Fin e)) (p : FacePoints f) :
    cutPoint R removed (Quot.mk _ p) = facePoint R p :=
  rfl

/-- The labelled closed sides still available for the second stage of the sewing. -/
def cutSide (R : CellRealization K M) (removed : Finset (Fin e))
    (p : Fin f × Fin 3) (t : EdgeDomain) : TreeCut R removed :=
  Quot.mk _ (slotPoint R p t)

theorem cutSide_continuous (R : CellRealization K M) (removed : Finset (Fin e))
    (p : Fin f × Fin 3) : Continuous (cutSide R removed p) := by
  show Continuous (fun t : EdgeDomain =>
    Quot.mk (sideIdentification R removed)
      ⟨p.1, StdSimplex.map (sideCorner p.2) ((R.edgeParameter p.1 p.2).symm t)⟩)
  exact continuous_quot_mk.comp (continuous_sigmaMk.comp
    ((StdSimplex.continuous_map (R := ℝ) (sideCorner p.2)).comp
      (R.edgeParameter p.1 p.2).symm.continuous))

theorem cutPoint_cutSide (R : CellRealization K M) (removed : Finset (Fin e))
    (p : Fin f × Fin 3) (t : EdgeDomain) :
    cutPoint R removed (cutSide R removed p t) = R.edgeMap (M.faceEdge p.1 p.2) t :=
  facePoint_slotPoint R p t

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
