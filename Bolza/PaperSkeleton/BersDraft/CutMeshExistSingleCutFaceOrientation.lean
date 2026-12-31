/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistSingleCutMesh
public import Bolza.TorusSideHandleRealizedDevelopment
import Bolza.TorusTwoHoledGeomAffineFanOrientation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistSingleCutFaceOrientation

open Model Geodesics
open CutMeshExistSingleCutMesh
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedMesh
open TorusTwoHoledGeomAffineFanOrientation
open TorusSideHandleFaceLiftData TorusSideHandleFanCorners
open TorusSideHandleRealizedDevelopment TorusSideHandleTreeSigns

/-- The actual single-cut realization retains ordered native lifts of
all its faces, on the same pieces and labels as the mesh. -/
theorem exists_singleCut_nativeFaceLifts (X : GenusTwo) (ξ : SimpleGeodesic X.val) :
    ∃ (A : Collars (fun _ : Fin 1 => ξ)) (D : Core A),
      ∀ k, ∃ T : RealizedPiece D k, Nonempty (NativeFaceLifts T) := by
  obtain ⟨A, D, hD⟩ := exists_singleCut_affineFans X ξ
  refine ⟨A, D, fun k => ?_⟩
  obtain ⟨B, hB⟩ := hD k
  exact ⟨realizeFan B, ⟨nativeFaceLifts_of_affine_fan B hB⟩⟩

/-- The signs required by the single-cuff winding proof on the selected
realizations. Each pair of slots at an interior edge cancels. -/
theorem exists_singleCut_faceOrientation (X : GenusTwo) (ξ : SimpleGeodesic X.val) :
    ∃ (A : Collars (fun _ : Fin 1 => ξ)) (D : Core A),
      ∀ k, ∃ (T : RealizedPiece D k) (sense : Fin T.f → ℤ),
        (∀ q, sense q ^ 2 = 1) ∧
          ∀ a ∉ T.mesh.boundaryEdges, CancelsAt T.cells sense a := by
  obtain ⟨A, D, hD⟩ := exists_singleCut_nativeFaceLifts X ξ
  refine ⟨A, D, fun k => ?_⟩
  obtain ⟨T, ⟨F⟩⟩ := hD k
  obtain ⟨sense, hsq, hcancel⟩ := face_orientation F
  exact ⟨T, sense, hsq, hcancel⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistSingleCutFaceOrientation
