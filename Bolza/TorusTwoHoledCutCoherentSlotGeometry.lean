/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutNumberedLeafReadout
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinementBoundary
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeHeight
import Bolza.PaperSkeleton.BersDraft.CutMeshTriangleBoundary
import Mathlib.Tactic.FinCases

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutCoherentSlotGeometry

open Set Topology Convexity PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.BersDraft
open CutMeshCellRealization CutTopologyTriangleProjection CutMeshTriangleBoundary
open CutMeshEqualityPantsNativeHeight CutMeshEqualityPantsNativeRefinementBoundary
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutMarkedClipping TorusTwoHoledCutCompatibleCore
open TorusTwoHoledCutLabelledFan TorusTwoHoledCutCoherentFaces TorusTwoHoledCutClippedRefinement
open TorusSideHandleAffineSlots TorusSideHandleClosedCorners
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {P : MarkedClipping c o} {d : ℕ} {C : CompatibleCore A}
variable {L : ClosedFaces C P d}

/-- The ordered closed slot endpoints give its labelled native edge. -/
theorem coherent_slot_is_leaf_edge (H : Coherence L) (q : RefinedFace P d) (i : Fin 3) :
    s(nativeSlot (L.patch q) i (StdSimplex.single 0),
      nativeSlot (L.patch q) i (StdSimplex.single 1)) ∈ triangleEdges q.2.val := by
  rw [nativeSlot_single, nativeSlot_single]
  fin_cases i
  · change s((L.patch q).x, (L.patch q).p) ∈ triangleEdges q.2.val
    rw [(H.vertices q).1, (H.vertices q).2.1]
    exact mem_insert _ _
  · change s((L.patch q).p, (L.patch q).q) ∈ triangleEdges q.2.val
    rw [(H.vertices q).2.1, (H.vertices q).2.2]
    exact mem_insert_of_mem _ (mem_insert _ _)
  · change s((L.patch q).q, (L.patch q).x) ∈ triangleEdges q.2.val
    rw [(H.vertices q).2.2, (H.vertices q).1]
    exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))

theorem coherent_corner_is_leaf_vertex (H : Coherence L) (q : RefinedFace P d) (i : Fin 3) :
    patchCorner (L.patch q) i ∈ vertexSet q.2.val := by
  fin_cases i
  · change (L.patch q).x ∈ vertexSet q.2.val
    rw [(H.vertices q).1]
    exact mem_insert _ _
  · change (L.patch q).p ∈ vertexSet q.2.val
    rw [(H.vertices q).2.1]
    exact mem_insert_of_mem _ (mem_insert _ _)
  · change (L.patch q).q ∈ vertexSet q.2.val
    rw [(H.vertices q).2.2]
    exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))

/-- Exact upstream description of the open affine parameter image. -/
def NativeSlotImages (X : Surface) : Prop :=
  ∀ (T : TrianglePatch X) (i : Fin 3),
    nativeSlot T i '' positiveWeights =
      openSpoke (nativeSlot T i (StdSimplex.single 0)) (nativeSlot T i (StdSimplex.single 1))

end Bolza.TorusTwoHoledCutCoherentSlotGeometry
