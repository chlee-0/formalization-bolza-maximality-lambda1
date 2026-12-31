/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleAffineCompression
public import Bolza.TorusTwoHoledCutFaceTracedFan
import Mathlib.Data.Fin.VecNotation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleFanCorners

open Set Topology Convexity PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedFanRealization
open TorusTwoHoledCutFaceTracedFan TorusTwoHoledCutNativeFanRealization
open TorusSideHandleAffineCompression TorusSideHandleClosedCorners TorusSideHandleClosedReadout
open TorusSideHandleOpenFaceTrace TorusSideHandleFaceLiftData

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {D : Core A} {k : Fin D.count}

/-- The pointwise face trace retained by the closed simplex construction. -/
def AffineFanCompression (B : FaceTracedFan D k) : Prop :=
  ∀ q, AffineFaceCompression D k (B.patch q) (B.simplex.faceMap q)

/-- The vertex labelling of the geometric simplex gives the exact corner
projection on the closed core, including at vertices on a cuff bank. -/
theorem faceTracedFan_corner_readout (B : FaceTracedFan D k) (h : AffineFanCompression B)
    (F : C((D.piece k), X.carrier)) (hF : ExtendsInverseCompression D k F)
    (q : Fin B.f) (i : Fin 3) :
    F (B.simplex.vertexPoint (B.mesh.corner q i)) = X.projection (patchCorner (B.patch q) i) := by
  rw [← B.simplex.faceVertex q i]
  exact readout_single_eq_projection_corner (B.patch q) (B.simplex.faceMap q) (h q) F hF i

theorem openFaceTrace_of_affine_fan (B : FaceTracedFan D k) (h : AffineFanCompression B) :
    OpenFaceTrace (toRealizedPiece (toPieceFan (toNativeFan B))) (fun q => patchParam (B.patch q)) := by
  intro q t ht hi
  exact projection_patchParam_eq_inverse (B.patch q) (B.simplex.faceMap q) (h q) t ht hi

/-- The literal affine parametrizations give the ordered native lifts on
the same indexed mesh that carries the bank cycles and angle sums. -/
def nativeFaceLifts_of_affine_fan (B : FaceTracedFan D k) (h : AffineFanCompression B) :
    NativeFaceLifts (toRealizedPiece (toPieceFan (toNativeFan B))) := by
  apply nativeFaceLifts_of_openTrace _ (fun q => patchParam (B.patch q))
    (openFaceTrace_of_affine_fan B h)
  · intro q
    simpa only [patchParam_single, patchCorner, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using (B.patch q).nondegenerate
  · intro q
    simp only [patchParam_single, patchCorner, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    <;> rfl

end Bolza.TorusSideHandleFanCorners
