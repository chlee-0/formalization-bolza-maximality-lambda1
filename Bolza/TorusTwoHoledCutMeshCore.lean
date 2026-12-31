/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutPieces
public import Bolza.PaperSkeleton.BersDraft.CutMeshCellRealization
public import Bolza.PaperSkeleton.BersDraft.CutMeshIncidenceCounts
public import Bolza.PaperSkeleton.BersDraft.CutTopologyTriangleProjection

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutMeshCore

open Set Topology MeasureTheory
open PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open TorusTwoHoledGeomMinimum TorusTwoHoledCutPieces
open scoped BigOperators

variable {S : GenusTwo}

/-- The two-cuff cut geometry before assigning a CW complex or Euler count.
The four signed banks keep their original cuff labels. -/
structure Pieces (c₀ α : SimpleGeodesic S.val) where
  collars : TwoCollars c₀ α
  count : ℕ
  piece : Fin count → Set S.val.carrier
  side : Fin count → Set S.val.carrier
  incident : Fin 2 × Bool → Fin count
  compactCover : (⋃ k, piece k) = core collars
  pieceDisjoint : Pairwise (fun k j => Disjoint (piece k) (piece j))
  pieceCompact : ∀ k, IsCompact (piece k)
  pieceConnected : ∀ k, IsConnected (piece k)
  sideOpen : ∀ k, IsOpen (side k)
  sideConnected : ∀ k, IsConnected (side k)
  sideDisjoint : Pairwise (fun k j => Disjoint (side k) (side j))
  cover : (⋃ k, side k) = (range c₀.path ∪ range α.path)ᶜ
  compress : ∀ k, ↥(side k) ≃ₜ ↥(interior (piece k))
  pieceBoundary : ∀ k, piece k \ interior (piece k) =
    ⋃ q : {q : Fin 2 × Bool // incident q = k}, bank collars q.val
  sideFrontier : ∀ k, frontier (side k) =
    ⋃ q : {q : Fin 2 × Bool // incident q = k}, trace c₀ α q.val.1

variable {c₀ α : SimpleGeodesic S.val}

/-- The compact CW cells and the geodesic triangles of one open side use
the same geometric labels. This specializes the mesh interface to two cuts. -/
structure PieceMesh (D : Pieces c₀ α) (k : Fin D.count) where
  cw : CWComplex (univ : Set (D.piece k))
  finiteCells : ∀ n, Finite (cw.cell n)
  dimension : ∀ n, IsEmpty (cw.cell (n + 3))
  v : ℕ
  e : ℕ
  f : ℕ
  mesh : SurfaceMesh v e f (boundaryCount D.incident k)
  cells : CellRealization cw mesh
  cuffLabel : Fin (boundaryCount D.incident k) ≃ {q : Fin 2 × Bool // D.incident q = k}
  cuffTrace : ∀ i, (⋃ j : Fin ((mesh.cycle i).length + 1),
    range (fun t : EdgeDomain => (cells.edgeMap ((mesh.cycle i).edge j) t).val)) =
      bank D.collars (cuffLabel i).val
  patch : Fin f → TrianglePatch S.val
  patchTrace : ∀ q, (patch q).face =ᵐ[PaperSkeleton.Model.volume S.val]
    {x | ∃ hx : x ∈ D.side k,
      (D.compress k ⟨x, hx⟩).val ∈ Subtype.val '' (cells.faceMap q '' positiveWeights)}
  faceDisjoint : Pairwise (fun q r => AEDisjoint (PaperSkeleton.Model.volume S.val) (patch q).face (patch r).face)
  cover : D.side k =ᵐ[PaperSkeleton.Model.volume S.val] ⋃ q, (patch q).face
  vertexAngle : ∀ a : Fin v,
    (∑ p ∈ (Finset.univ : Finset (Fin f × Fin 3)).filter
        (fun p => mesh.corner p.1 p.2 = a), (patch p.1).angle p.2) =
      if a ∈ PaperSkeleton.BersDraft.CutMeshIncidenceCounts.boundaryVertices mesh
      then Real.pi else 2 * Real.pi

end Bolza.TorusTwoHoledCutMeshCore
