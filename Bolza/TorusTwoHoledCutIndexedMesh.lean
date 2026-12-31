/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedCore
public import Bolza.PaperSkeleton.BersDraft.CutMeshCellRealization
public import Bolza.PaperSkeleton.BersDraft.CutMeshIncidenceCounts
public import Bolza.PaperSkeleton.BersDraft.CutTopologyTriangleProjection

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutIndexedMesh

open Set Topology MeasureTheory
open PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshIncidenceCounts (boundaryVertices)
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open TorusTwoHoledCutIndexedCore
open scoped BigOperators

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}

/-- The same labels represent the compact cells and the native open
triangle patches. Only the signed bank indexing depends on cuff count. -/
structure RealizedPiece (D : Core A) (k : Fin D.count) where
  cw : CWComplex (univ : Set (D.piece k))
  finiteCells : ∀ d, Finite (cw.cell d)
  dimension : ∀ d, IsEmpty (cw.cell (d + 3))
  v : ℕ
  e : ℕ
  f : ℕ
  mesh : SurfaceMesh v e f (boundaryCount D.incident k)
  cells : CellRealization cw mesh
  cuffLabel : Fin (boundaryCount D.incident k) ≃ {q : Fin n × Bool // D.incident q = k}
  cuffTrace : ∀ i, (⋃ j : Fin ((mesh.cycle i).length + 1),
    range (fun t : EdgeDomain => (cells.edgeMap ((mesh.cycle i).edge j) t).val)) =
      bank A (cuffLabel i).val
  patch : Fin f → TrianglePatch X
  patchTrace : ∀ q, (patch q).face =ᵐ[PaperSkeleton.Model.volume X]
    {x | ∃ hx : x ∈ D.side k,
      (D.compress k ⟨x, hx⟩).val ∈ Subtype.val '' (cells.faceMap q '' positiveWeights)}
  faceDisjoint : Pairwise (fun q r => AEDisjoint (PaperSkeleton.Model.volume X) (patch q).face (patch r).face)
  cover : D.side k =ᵐ[PaperSkeleton.Model.volume X] ⋃ q, (patch q).face
  vertexAngle : ∀ a : Fin v,
    (∑ p ∈ (Finset.univ : Finset (Fin f × Fin 3)).filter
        (fun p => mesh.corner p.1 p.2 = a), (patch p.1).angle p.2) =
      if a ∈ boundaryVertices mesh then Real.pi else 2 * Real.pi

/-- The simultaneous finite realization for an indexed family of cuffs.
This is the geometry obligation before orientable capped parity. -/
def RealizedCutData (n : ℕ) : Prop :=
  ∀ (S : GenusTwo) (c : Fin n → SimpleGeodesic S.val),
    Pairwise (fun i j => Disjoint (range (c i).path) (range (c j).path)) →
    ∃ (A : Collars c) (D : Core A), ∀ k, Nonempty (RealizedPiece D k)

/-- Single-cuff supplier shared with the separating-side handle construction.
Both pieces, when there are two, come from one truncation of the given cuff. -/
def SingleCutMeshData : Prop :=
  ∀ (S : GenusTwo) (ξ : SimpleGeodesic S.val),
    ∃ (A : Collars (fun _ : Fin 1 => ξ)) (D : Core A),
      ∀ k, Nonempty (RealizedPiece D k)

theorem singleCutMeshData_of_upstream (h : RealizedCutData 1) : SingleCutMeshData := by
  intro S ξ
  exact h S (fun _ => ξ) (fun _ _ hij => (hij (Subsingleton.elim _ _)).elim)

end Bolza.TorusTwoHoledCutIndexedMesh
