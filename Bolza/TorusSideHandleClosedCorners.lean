/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleClosedReadout
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleClosedCorners

open Set Topology Convexity PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open ThinPartFanTriangles ThinPartNativeHalfspaces
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedMesh
open TorusSideHandleClosedReadout TorusSideHandleOpenFaceTrace TorusSideHandleFaceLiftData
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {D : Core A} {k : Fin D.count}

/-- The ordered vertices of the recorded native patch. -/
def patchCorner (P : TrianglePatch X) (i : Fin 3) : ℍ := (![P.x, P.p, P.q] : Fin 3 → ℍ) i

private theorem patchCorner_mem (P : TrianglePatch X) (i : Fin 3) : patchCorner P i ∈ triangle P.x P.p P.q := by
  fin_cases i
  · exact ⟨0, 0, le_rfl, le_rfl, by norm_num, by simp [patchCorner]⟩
  · exact ⟨1, 0, zero_le_one, le_rfl, by norm_num, by simp [patchCorner]⟩
  · exact ⟨0, 1, le_rfl, zero_le_one, by norm_num, by simp [patchCorner]⟩

/-- It suffices that the readout of a realized vertex equals the
projection of the corresponding native corner. The branch then fixes
the actual corner upstairs. -/
theorem closedFaceLift_single_of_corner (T : RealizedPiece D k) (F : C((D.piece k), X.carrier))
    (hF : ExtendsInverseCompression D k F) (q : Fin T.f) (i : Fin 3)
    (hi : F (T.cells.vertexPoint (T.mesh.corner q i)) = X.projection (patchCorner (T.patch q) i)) :
    closedFaceLift T F hF q (StdSimplex.single i) = patchCorner (T.patch q) i := by
  apply closedFaceLift_eq_of_projects T F hF q _ (patchCorner_mem (T.patch q) i)
  rw [T.cells.faceVertex]
  exact hi.symm

/-- Projected corner values on the actual closed readout give the
ordered nondegenerate lifts required by the slot development. -/
def nativeFaceLifts_of_closedCorners (T : RealizedPiece D k) (F : C((D.piece k), X.carrier))
    (hF : ExtendsInverseCompression D k F)
    (hcorner : ∀ q i,
      F (T.cells.vertexPoint (T.mesh.corner q i)) = X.projection (patchCorner (T.patch q) i)) :
    NativeFaceLifts T := by
  have hsingle (q : Fin T.f) (i : Fin 3) := closedFaceLift_single_of_corner T F hF q i (hcorner q i)
  apply nativeFaceLifts_of_openTrace T (closedFaceLift T F hF) (openFaceTrace_closedFaceLift T F hF)
  · intro q
    simpa only [hsingle, patchCorner, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using (T.patch q).nondegenerate
  · intro q
    simp only [hsingle, patchCorner, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

end Bolza.TorusSideHandleClosedCorners
