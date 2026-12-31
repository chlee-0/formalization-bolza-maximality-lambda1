/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedSimplexCW
public import Bolza.TorusTwoHoledCutRealizeInCollars

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutIndexedFanRealization

open Set Topology MeasureTheory
open PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshIncidenceCounts (boundaryVertices)
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedCollars TorusTwoHoledCutIndexedMesh
open TorusTwoHoledCutRealizeInCollars
open TorusTwoHoledCutIndexedSimplexData TorusTwoHoledCutIndexedSimplexCW
open scoped BigOperators

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}

/-- The actual fan on a compact piece, before forming the finite CW
complex. The patch and bank traces refer to its geometric simplex maps. -/
structure PieceFan (D : Core A) (k : Fin D.count) where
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
    {x | ∃ hx : x ∈ D.side k,
      (D.compress k ⟨x, hx⟩).val ∈ Subtype.val '' (simplex.faceMap q '' positiveWeights)}
  faceDisjoint : Pairwise (fun q r => AEDisjoint (PaperSkeleton.Model.volume X) (patch q).face (patch r).face)
  cover : D.side k =ᵐ[PaperSkeleton.Model.volume X] ⋃ q, (patch q).face
  vertexAngle : ∀ a : Fin v,
    (∑ p ∈ (Finset.univ : Finset (Fin f × Fin 3)).filter
        (fun p => mesh.corner p.1 p.2 = a), (patch p.1).angle p.2) =
      if a ∈ boundaryVertices mesh then Real.pi else 2 * Real.pi

def toRealizedPiece {D : Core A} {k : Fin D.count} (F : PieceFan D k) : RealizedPiece D k where
  cw := complex F.simplex
  finiteCells := complex_finite F.simplex
  dimension := complex_dim F.simplex
  v := F.v
  e := F.e
  f := F.f
  mesh := F.mesh
  cells := realization F.simplex
  cuffLabel := F.cuffLabel
  cuffTrace := F.cuffTrace
  patch := F.patch
  patchTrace := F.patchTrace
  faceDisjoint := F.faceDisjoint
  cover := F.cover
  vertexAngle := F.vertexAngle

/-- The remaining indexed clipping input on the chosen Fermi collars.
The fan has the actual signed boundary cycles and native triangle patches. -/
def FansInCollars (n : ℕ) [NeZero n] : Prop :=
  ∀ (S : GenusTwo) (c : Fin n → SimpleGeodesic S.val)
    (hd : Pairwise (fun i j => Disjoint (range (c i).path) (range (c j).path))),
    let A := (exists_collars c hd).some
    ∃ D : Core A, ∀ k, Nonempty (PieceFan D k)

/-- The finite CW and attaching-map part of the indexed realization
follows from the fan on the same core. -/
theorem realizeInCollars_of_fans (n : ℕ) [NeZero n] (h : FansInCollars n) :
    RealizeInCollars n := by
  intro S c hd
  obtain ⟨D, hD⟩ := h S c hd
  refine ⟨D, fun k => ?_⟩
  obtain ⟨F⟩ := hD k
  exact ⟨toRealizedPiece F⟩

end Bolza.TorusTwoHoledCutIndexedFanRealization
