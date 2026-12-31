/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshSideData
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNumberedRealization
import Bolza.PaperSkeleton.BersDraft.CutMeshExistNumberedPatchFields

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCoreTriangulation

open CutMeshSideData CutMeshPolygonMarks CutMeshExistRefinedFaces CutMeshExistRefinedFaceLabels
open CutMeshExistNumberedCuffCycles CutMeshExistNumberedPatchFields
open CutMeshEqualityPantsRefinedCWRealization CutMeshEqualityPantsNumberedSurfaceMesh
open CutMeshEqualityPantsNumberedRealization CutTopologyCuffAxes

/-- A single marked core and subdivision depth supply the actual mesh
and native triangle patches of every component of the three-cuff cut. -/
theorem coreMeshTriangulationData : CoreMeshTriangulationData := by
  intro X c D
  obtain ⟨A⟩ := exists_cuffAxes c
  obtain ⟨P⟩ := exists_markedPolygonFamily A D UpperHalfPlane.I
  obtain ⟨n, hfields⟩ := exists_numbered_cw_patch_fields P
  refine ⟨P.core, fun k => ?_⟩
  letI refinedFacesFinite : Finite (RefinedFace P k n) := refinedFace_finite P k n
  letI refinedVerticesFinite : Finite (refinedVertexLabels P k n) :=
    (refinedVertexLabels_finite P k n).to_subtype
  letI refinedEdgesFinite : Finite (refinedEdgeLabels P k n) :=
    (refinedEdgeLabels_finite P k n).to_subtype
  let φ := Finite.equivFin (RefinedFace P k n)
  let ν := Finite.equivFin (refinedVertexLabels P k n)
  let η := Finite.equivFin (refinedEdgeLabels P k n)
  let K := realizedRefinedPieceCW P k n
  let M := numberedRefinedSurfaceMesh φ ν η
  let R := numberedRefinedCellRealization φ ν η
  have hcuff := numberedRefinedCell_cuffTrace φ ν η
  obtain ⟨patch, htrace, hdisjoint, hcover, hangle⟩ :=
    hfields k _ _ _ φ ν K M R (numberedRefinedCell_faceMap φ ν η) (fun _ _ => rfl) hcuff
  exact ⟨K, ⟨{
    v := Nat.card (refinedVertexLabels P k n)
    e := Nat.card (refinedEdgeLabels P k n)
    f := Nat.card (RefinedFace P k n)
    mesh := M
    cells := R
    cuffLabel := cuffLabel P k
    cuffTrace := hcuff
    patch := patch
    patchTrace := htrace
    faceDisjoint := hdisjoint
    cover := hcover
    vertexAngle := hangle }⟩⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCoreTriangulation
