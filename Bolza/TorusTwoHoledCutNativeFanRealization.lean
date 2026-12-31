/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutNativeFanCoverage
public import Bolza.TorusTwoHoledCutIndexedFanRealization

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutNativeFanRealization

open Set Topology MeasureTheory
open PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshIncidenceCounts (boundaryVertices)
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedCollars
open TorusTwoHoledCutIndexedSimplexData TorusTwoHoledCutIndexedFanRealization
open TorusTwoHoledCutNativeFanCoverage
open scoped BigOperators

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}

/-- Geometric data of a clipped fan. The original side sees a null trace
for every edge and the corresponding native triangle for every open face. -/
structure NativeFan (D : Core A) (k : Fin D.count) where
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
  edgeNull : ∀ a, PaperSkeleton.Model.volume X (pullToSide D k (range (simplex.edgeMap a))) = 0
  vertexAngle : ∀ a : Fin v,
    (∑ p ∈ (Finset.univ : Finset (Fin f × Fin 3)).filter
        (fun p => mesh.corner p.1 p.2 = a), (patch p.1).angle p.2) =
      if a ∈ boundaryVertices mesh then Real.pi else 2 * Real.pi

/-- No independent almost-everywhere coverage or disjointness input is
needed for the native patches of the given fan. -/
def toPieceFan {D : Core A} {k : Fin D.count} (F : NativeFan D k) : PieceFan D k where
  v := F.v
  e := F.e
  f := F.f
  mesh := F.mesh
  simplex := F.simplex
  cuffLabel := F.cuffLabel
  cuffTrace := F.cuffTrace
  patch := F.patch
  patchTrace := F.patchTrace
  faceDisjoint := native_face_disjoint F.simplex F.patch F.patchTrace
  cover := native_side_cover F.simplex F.patch F.patchTrace F.edgeNull
  vertexAngle := F.vertexAngle

/-- Reduce the common fan input for one and two cuffs to the compact
core and the local geometric face and edge traces. -/
theorem fansInCollars_of_native_fans (n : ℕ) [NeZero n]
    (h : ∀ (S : GenusTwo) (c : Fin n → SimpleGeodesic S.val)
      (hd : Pairwise (fun i j => Disjoint (range (c i).path) (range (c j).path))),
      let A := (exists_collars c hd).some
      ∃ D : Core A, ∀ k, Nonempty (NativeFan D k)) :
    FansInCollars n := by
  intro S c hd
  obtain ⟨D, hD⟩ := h S c hd
  refine ⟨D, fun k => ?_⟩
  obtain ⟨F⟩ := hD k
  exact ⟨toPieceFan F⟩

end Bolza.TorusTwoHoledCutNativeFanRealization
