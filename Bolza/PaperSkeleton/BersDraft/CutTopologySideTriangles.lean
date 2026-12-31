/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyCWInputs
public import Bolza.PaperSkeleton.BersDraft.CutTopologySideArea
public import Bolza.PaperSkeleton.BersDraft.CutTopologyTriangleProjection

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologySideTriangles

open Set Topology MeasureTheory Filter Model Geodesics
open CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCutPieces
open CutTopologyCWInputs CutTopologySideArea CutTopologyTriangleProjection
open scoped BigOperators

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}

/-- The cell, incidence, and metric identities supplied by a geodesic
triangulation of a cut piece with its signed geodesic boundary. The CW cells
are counted on the compact core. Face areas refer to the original open side. -/
structure SideTriangleData (C : CutCore A) (k : Fin C.count) (K : PieceCW C k) where
  interiorVertices : ℕ
  boundaryVertices : ℕ
  interiorEdges : ℕ
  boundaryEdges : ℕ
  vertices : Nat.card (K.complex.cell 0) = interiorVertices + boundaryVertices
  edges : Nat.card (K.complex.cell 1) = interiorEdges + boundaryEdges
  edgeIncidences : 3 * Nat.card (K.complex.cell 2) = 2 * interiorEdges + boundaryEdges
  boundaryIncidences : boundaryEdges = boundaryVertices
  patch : Fin (Nat.card (K.complex.cell 2)) → TrianglePatch X
  faceDisjoint : Pairwise (fun f g => AEDisjoint (Model.volume X) (patch f).face (patch g).face)
  cover : side C k =ᵐ[Model.volume X] ⋃ f, (patch f).face
  starAngles : (∑ f, ∑ j, (patch f).angle j) =
    2 * Real.pi * (interiorVertices : ℝ) + Real.pi * (boundaryVertices : ℝ)

/-- The remaining geometric existence input. The compact core CW model
and the area and incidence data come from the same triangulation. -/
def CoreGeodesicTriangulationData : Prop :=
  ∀ {X : GenusTwo} {c : Fin 3 → SimpleGeodesic X.val} {A : CuffCollars c}
    (C : CutCore A) (k : Fin C.count), ∃ K : PieceCW C k, Nonempty (SideTriangleData C k K)

/-- Null edges and vertices contribute no area when summing the triangle defects. -/
theorem sideArea_eq_defect_sum {C : CutCore A} {k : Fin C.count} {K : PieceCW C k}
    (T : SideTriangleData C k K) :
    sideArea C k = ∑ f, (Real.pi - ∑ j, (T.patch f).angle j) := by
  have hmeasure := measure_congr T.cover
  have hsum := measure_iUnion₀ T.faceDisjoint
    (fun f => (T.patch f).measurable_face.nullMeasurableSet)
  rw [tsum_fintype] at hsum
  change (Model.volume X (side C k)).toReal = _
  rw [hmeasure, hsum, ENNReal.toReal_sum (fun f _ => native_volume_ne_top X (T.patch f).face)]
  apply Finset.sum_congr rfl
  intro f _
  exact (T.patch f).area_eq_defect

end Bolza.PaperSkeleton.BersDraft.CutTopologySideTriangles
