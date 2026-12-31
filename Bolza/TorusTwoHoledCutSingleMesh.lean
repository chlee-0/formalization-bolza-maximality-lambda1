/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutSingleFan
public import Bolza.TorusTwoHoledCutIndexedCollars
public import Bolza.TorusTwoHoledCutIndexedFanRealization
public import Bolza.TorusTwoHoledCutNativeFanRealization
public import Bolza.TorusSideHandleFaceLiftData

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutSingleMesh

open Set PaperSkeleton.Model PaperSkeleton.Geodesics
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedCollars TorusTwoHoledCutCompatibleCore
open TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedRefinement
open TorusTwoHoledCutLabelledFan TorusTwoHoledCutCoherentFaces
open TorusTwoHoledCutSingleFan TorusTwoHoledCutIndexedMesh
open TorusTwoHoledCutIndexedFanRealization TorusTwoHoledCutNativeFanRealization
open TorusTwoHoledCutFaceTracedFan TorusSideHandleFanCorners TorusSideHandleFaceLiftData

/-- The realized one-cuff mesh and the native face lifts on those very cells. -/
theorem exists_single_cut_mesh_with_face_lifts (S : GenusTwo) (ξ : SimpleGeodesic S.val) :
    ∃ (A : Collars (fun _ : Fin 1 => ξ)) (D : Core A),
      ∀ k, ∃ T : RealizedPiece D k, Nonempty (NativeFaceLifts T) := by
  let c (_ : Fin 1) := ξ
  have hd : Pairwise (fun i j => Disjoint (range (c i).path) (range (c j).path)) :=
    fun i j hij => (hij (Subsingleton.elim i j)).elim
  obtain ⟨A⟩ := exists_collars c hd
  obtain ⟨C⟩ := exists_compatible_core A
  obtain ⟨P⟩ := exists_marked_clipping (Nat.le_trans (Nat.le_succ 1) (Nat.le_succ 2))
    c UpperHalfPlane.I
  obtain ⟨d, L, H⟩ := exists_coherent_faces C P
  refine ⟨A, C.core, fun k => ?_⟩
  letI finiteLeaves : Finite (RefinedFace P d) := refinedFace_finite P d
  let E := (Finite.equivFin (SideFace L k)).symm
  obtain ⟨B, hB⟩ := exists_single_fan H E
  exact ⟨toRealizedPiece (toPieceFan (toNativeFan B)), ⟨nativeFaceLifts_of_affine_fan B hB⟩⟩

/-- The actual one-cuff mesh supplier on the original proposition. -/
theorem singleCutMeshData : SingleCutMeshData := by
  intro S ξ
  obtain ⟨A, D, hD⟩ := exists_single_cut_mesh_with_face_lifts S ξ
  refine ⟨A, D, fun k => ?_⟩
  obtain ⟨T, _⟩ := hD k
  exact ⟨T⟩

end Bolza.TorusTwoHoledCutSingleMesh
