/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutNativeFanRealization
import Bolza.TorusTwoHoledCutSimplexFaceFrontier
import Bolza.TorusTwoHoledCutPullToSideTopology
import Bolza.TorusTwoHoledCutOpenTraceMeasure
import Bolza.PaperSkeleton.ClosedGeodesicsLoops

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutFaceTracedFan

open Set Topology MeasureTheory
open PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshIncidenceCounts (boundaryVertices)
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedSimplexData
open TorusTwoHoledCutNativeFanCoverage TorusTwoHoledCutNativeFanRealization
open TorusTwoHoledCutSimplexFaceFrontier TorusTwoHoledCutPullToSideTopology
open TorusTwoHoledCutOpenTraceMeasure
open scoped BigOperators

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {D : Core A} {k : Fin D.count} {v e f b : ℕ} {M : SurfaceMesh v e f b}

private theorem patch_face_closed (T : TrianglePatch X) : IsClosed T.face :=
  ((ThinPartTriangleSquare.triangle_compact T.x T.p T.q).image
    (PaperSkeleton.ClosedGeodesicsLoops.projection_continuous X)).isClosed

/-- The boundary of a realized open face pulls back into the null
difference between that open face and its closed native triangle. -/
theorem edge_null_of_face_trace (F : SimplexData (Y := D.piece k) M)
    (patch : Fin f → TrianglePatch X)
    (htrace : ∀ q, (patch q).face =ᵐ[PaperSkeleton.Model.volume X]
      pullToSide D k (F.faceMap q '' positiveWeights)) (a : Fin e) :
    PaperSkeleton.Model.volume X (pullToSide D k (range (F.edgeMap a))) = 0 := by
  obtain ⟨q, hq⟩ := edge_in_closed_face F a
  have hO := pullToSide_isOpen (D := D) (k := k) (open_face_isOpen F q)
  have hc := open_trace_closure_subset hO (patch_face_closed (patch q)) (htrace q)
  apply measure_mono_null _ (closed_trace_sdiff_null (htrace q))
  rintro x ⟨hx, u, hu, he⟩
  have hcl : x ∈ pullToSide D k (closure (F.faceMap q '' positiveWeights)) :=
    ⟨hx, u, hq hu, he⟩
  refine ⟨hc (pullToSide_closure _ hcl), ?_⟩
  rintro ⟨hx', w, hw, hf⟩
  have huw : u = w := Subtype.ext (he.trans hf.symm)
  rw [← huw] at hw
  exact disjoint_left.mp (edge_avoids_open_face F a q) hu hw

/-- Geometric fan input with the face traces and boundary cycles of the
actual cut. The native measure of every transported edge is derived. -/
structure FaceTracedFan (D : Core A) (k : Fin D.count) where
  v : ℕ
  e : ℕ
  f : ℕ
  mesh : SurfaceMesh v e f (boundaryCount D.incident k)
  simplex : SimplexData (Y := D.piece k) mesh
  cuffLabel : Fin (boundaryCount D.incident k) ≃ {q : Fin n × Bool // D.incident q = k}
  cuffTrace : ∀ i, (⋃ j : Fin ((mesh.cycle i).length + 1),
    range (fun t : EdgeDomain => (simplex.edgeMap ((mesh.cycle i).edge j) t).val)) =
      bank A (cuffLabel i).val
  patch : Fin f → TrianglePatch X
  patchTrace : ∀ q, (patch q).face =ᵐ[PaperSkeleton.Model.volume X]
    pullToSide D k (simplex.faceMap q '' positiveWeights)
  vertexAngle : ∀ a : Fin v,
    (∑ p ∈ (Finset.univ : Finset (Fin f × Fin 3)).filter
        (fun p => mesh.corner p.1 p.2 = a), (patch p.1).angle p.2) =
      if a ∈ boundaryVertices mesh then Real.pi else 2 * Real.pi

def toNativeFan (F : FaceTracedFan D k) : NativeFan D k where
  v := F.v
  e := F.e
  f := F.f
  mesh := F.mesh
  simplex := F.simplex
  cuffLabel := F.cuffLabel
  cuffTrace := F.cuffTrace
  patch := F.patch
  patchTrace := F.patchTrace
  edgeNull := edge_null_of_face_trace F.simplex F.patch F.patchTrace
  vertexAngle := F.vertexAngle

end Bolza.TorusTwoHoledCutFaceTracedFan
