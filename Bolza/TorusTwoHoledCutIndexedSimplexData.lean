/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshCellRealization

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutIndexedSimplexData

open Set Topology Convexity
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization

/-- Finite simplex labels of the piece, graded for the CW constructor. -/
def CellIndex (v e f : ℕ) : ℕ → Type
  | 0 => Fin v
  | 1 => Fin e
  | 2 => Fin f
  | _ + 3 => Empty

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}

def openImage (vertex : Fin v → Y) (edge : Fin e → C(EdgeDomain, Y))
    (face : Fin f → C(FaceDomain, Y)) : (d : ℕ) → CellIndex v e f d → Set Y
  | 0, a => {vertex a}
  | 1, a => edge a '' positiveWeights
  | 2, q => face q '' positiveWeights
  | _ + 3, i => nomatch i

/-- The geometric simplex maps before forming a CW complex. The edge
parameters record literal attaching maps. The open fibres are taken
against the whole closed simplex. -/
structure SimplexData (M : SurfaceMesh v e f b) where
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
  edgeFibre : ∀ a, ∀ u ∈ positiveWeights, ∀ t, edgeMap a u = edgeMap a t → u = t
  faceFibre : ∀ q, ∀ u ∈ positiveWeights, ∀ t, faceMap q u = faceMap q t → u = t
  disjointOpen : (univ : Set (Σ d, CellIndex v e f d)).PairwiseDisjoint
    (fun di => openImage vertexPoint edgeMap faceMap di.1 di.2)
  coverClosed : (⋃ q, range (faceMap q)) = univ

end Bolza.TorusTwoHoledCutIndexedSimplexData
