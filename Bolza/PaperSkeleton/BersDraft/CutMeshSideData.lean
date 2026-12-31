/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshCellRealization
public import Bolza.PaperSkeleton.BersDraft.CutMeshIncidenceCounts
public import Bolza.PaperSkeleton.BersDraft.CutTopologySideTriangles

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshSideData

open Set Topology MeasureTheory Model Geodesics Theta
open CutMeshBase CutMeshCellRealization CutMeshIncidenceCounts
open CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCWInputs CutTopologyCutPieces
open CutTopologyCoreEuler CutTopologyTruncation CutTopologyTriangleProjection
open scoped BigOperators

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}

/-- One mesh labels the compact CW cells, the signed boundary circles,
and the native triangle patches of an open side of the cut. -/
structure SideMeshData (C : CutCore A) (k : Fin C.count) (K : PieceCW C k) where
  v : ℕ
  e : ℕ
  f : ℕ
  mesh : SurfaceMesh v e f (C.boundaryCount k)
  cells : CellRealization K.complex mesh
  cuffLabel : Fin (C.boundaryCount k) ≃ {q : Fin 3 × Bool // C.incident q = k}
  cuffTrace : ∀ i, (⋃ j : Fin ((mesh.cycle i).length + 1),
    range (fun t : EdgeDomain => (cells.edgeMap ((mesh.cycle i).edge j) t).val)) =
      boundary A (cuffLabel i).val
  patch : Fin f → TrianglePatch X
  patchTrace : ∀ q, (patch q).face =ᵐ[Model.volume X]
    {x | ∃ hx : x ∈ cuffComplement c,
      (C.compression ⟨x, hx⟩).val ∈ Subtype.val '' (cells.faceMap q '' positiveWeights)}
  faceDisjoint : Pairwise (fun q r => AEDisjoint (Model.volume X) (patch q).face (patch r).face)
  cover : side C k =ᵐ[Model.volume X] ⋃ q, (patch q).face
  vertexAngle : ∀ a : Fin v,
    (∑ p ∈ (Finset.univ : Finset (Fin f × Fin 3)).filter
        (fun p => mesh.corner p.1 p.2 = a), (patch p.1).angle p.2) =
      if a ∈ boundaryVertices mesh then Real.pi else 2 * Real.pi

/-- Choose a single compatible core before supplying its labelled meshes. -/
def CoreMeshTriangulationData : Prop :=
  ∀ {X : GenusTwo} {c : Fin 3 → SimpleGeodesic X.val} (A : CuffCollars c),
    ∃ C : CutCore A, ∀ k : Fin C.count, ∃ K : PieceCW C k, Nonempty (SideMeshData C k K)

/-- The compact pants case is needed on the actual realized mesh for which
the Euler count was computed. -/
def CoreMeshPantsClassification : Prop :=
  ∀ {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
    (C : CutCore A) (k : Fin C.count) (K : PieceCW C k) (_T : SideMeshData C k K),
    eulerCount K.complex = -1 → C.boundaryCount k = 3 →
      Nonempty (C.interior k ≃ₜ interior pantsRegion)

end Bolza.PaperSkeleton.BersDraft.CutMeshSideData
