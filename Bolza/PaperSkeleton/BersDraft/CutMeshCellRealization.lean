/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshBase
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.ContinuousMap.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshCellRealization

open Set Topology Convexity CutMeshBase

abbrev EdgeDomain := StdSimplex ℝ (Fin 2)
abbrev FaceDomain := StdSimplex ℝ (Fin 3)

/-- The sides of the standard triangle run from corner i to corner i+1. -/
def sideCorner (i : Fin 3) (j : Fin 2) : Fin 3 :=
  if j = 0 then i else i + 1

def positiveWeights {n : ℕ} : Set (StdSimplex ℝ (Fin n)) :=
  {t | ∀ j, 0 < t.weights j}

/-- The cell maps keep the actual attaching parameters, including when an
edge has two slots on one face, or both its end vertices have the same label. -/
structure CellRealization {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
    (K : CWComplex (univ : Set Y)) (M : SurfaceMesh v e f b) where
  vertexCell : Fin v ≃ K.cell 0
  edgeCell : Fin e ≃ K.cell 1
  faceCell : Fin f ≃ K.cell 2
  vertexPoint : Fin v → Y
  edgeMap : Fin e → C(EdgeDomain, Y)
  faceMap : Fin f → C(FaceDomain, Y)
  edgeCorner : Fin e → Fin 2 → Fin v
  edgeEnds : ∀ a, M.ends a = s(edgeCorner a 0, edgeCorner a 1)
  edgeVertex : ∀ a j, edgeMap a (StdSimplex.single j) = vertexPoint (edgeCorner a j)
  faceVertex : ∀ q i, faceMap q (StdSimplex.single i) = vertexPoint (M.corner q i)
  edgeParameter : Fin f → Fin 3 → EdgeDomain ≃ₜ EdgeDomain
  faceSide : ∀ q i t, faceMap q (StdSimplex.map (sideCorner i) t) =
    edgeMap (M.faceEdge q i) (edgeParameter q i t)
  vertexOpenCell : ∀ a,
    {vertexPoint a} = K.map 0 (vertexCell a) '' Metric.ball 0 1
  edgeOpenCell : ∀ a,
    edgeMap a '' positiveWeights = K.map 1 (edgeCell a) '' Metric.ball 0 1
  faceOpenCell : ∀ q,
    faceMap q '' positiveWeights = K.map 2 (faceCell q) '' Metric.ball 0 1
  edgeInjOn : ∀ a, InjOn (edgeMap a) positiveWeights
  faceInjOn : ∀ q, InjOn (faceMap q) positiveWeights

end Bolza.PaperSkeleton.BersDraft.CutMeshCellRealization
