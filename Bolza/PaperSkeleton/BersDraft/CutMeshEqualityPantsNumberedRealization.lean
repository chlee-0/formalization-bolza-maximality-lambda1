/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNumberedSurfaceMesh
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedCWRealization
import Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotParameter
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNumberedRealization

open Set Topology Model Geodesics Convexity
open CutMeshCellRealization CutMeshClosedFan CutMeshPolygonMarks CutMeshTriangleBoundary
open CutMeshExistRefinedFaces CutMeshExistRefinedCharacteristic CutMeshExistRefinedFaceLabels
open CutMeshExistNumberedCuffCycles CutMeshExistSlotParameter
open CutMeshEqualityPantsEdgeInterval CutMeshEqualityPantsNumberedCellMaps
open CutMeshEqualityPantsNumberedSurfaceMesh CutMeshEqualityPantsRefinedCutIncidence
open CutMeshEqualityPantsRefinedCWCells CutMeshEqualityPantsRefinedCWRealization
open CutMeshEqualityPantsRefinedCWStrata CutMeshEqualityPantsRefinedSimplexSides
open CutMeshEqualityPantsNativeSideConverse
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCWInputs
open CutTopologyTruncation
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}
variable {P : MarkedPolygonFamily A D x} {k : Fin P.core.count} {n v e f : ℕ}

private theorem refinedSlotMap_injOn (S : RefinedFace P k n) (i : Fin 3) :
    InjOn (refinedSlotMap S i) positiveWeights := by
  let he := cyclicSlot_mem S.2.val i
  intro t ht u _ hu
  have h₀ := ht 0
  have h₁ := ht 1
  let a := nativeCorner S.2.val i
  let b := nativeCorner S.2.val (i + 1)
  have hne : a ≠ b := edge_end_ne S.2.val (refinedFace_det_ne S) he
  have ht' : (edgeInterval t).val ∈ Ioo (0 : ℝ) 1 := by
    rw [edgeInterval_val]
    exact ⟨h₁, by linarith only [h₀, t.total_fin_two]⟩
  have hm : (refinedEdgePoint S he t).val ∈ openSpoke a b := by
    change (spokeChart a b hne (edgeInterval t)).val ∈ openSpoke a b
    exact (spokeChart_open a b hne (edgeInterval t)).mpr ht'
  apply (refinedEdgeChart S he).injective
  apply Subtype.ext
  exact refined_edge_open_fibre P n S.2.property he
    (u := parentPoint S (refinedEdgePoint S he t))
    (v := parentPoint S (refinedEdgePoint S he u)) hm
    (refinedEdgeChart S he u).property (congrArg Subtype.val hu)

private theorem refinedCW_open_cast (d : ℕ) (i : refinedCellIndex P k n d) :
    (realizedRefinedPieceCW P k n).complex.map d
      (Equiv.cast (realizedRefinedPieceCW_cell P k n d).symm i) '' Metric.ball 0 1 =
      refinedCellMap P k n d i '' Metric.ball 0 1 := by
  have hm : (realizedRefinedPieceCW P k n).complex.map d
      (Equiv.cast (realizedRefinedPieceCW_cell P k n d).symm i) = refinedCellMap P k n d i := by
    rw [realizedRefinedPieceCW_map] <;> simp
  exact congrArg (fun m : PartialEquiv (Fin d → ℝ) (P.core.piece k) => m '' Metric.ball 0 1) hm

private def numberedParameter (η : refinedEdgeLabels P k n ≃ Fin e)
    (S : RefinedFace P k n) (i : Fin 3) : EdgeDomain ≃ₜ EdgeDomain :=
  Classical.choose (exists_numberedRefinedSideParameter η S i)

private theorem numberedParameter_side (η : refinedEdgeLabels P k n ≃ Fin e)
    (S : RefinedFace P k n) (i : Fin 3) (t : EdgeDomain) :
    refinedSimplexMap S (StdSimplex.map (sideCorner i) t) =
      numberedRefinedEdgeMap η (numberedRefinedSide η S i) (numberedParameter η S i t) :=
  Classical.choose_spec (exists_numberedRefinedSideParameter η S i) t

/-- Number the actual CW cells and retain all of their closed attaching maps. -/
@[no_expose] def numberedRefinedCellRealization (φ : RefinedFace P k n ≃ Fin f)
    (ν : refinedVertexLabels P k n ≃ Fin v) (η : refinedEdgeLabels P k n ≃ Fin e) :
    CellRealization (realizedRefinedPieceCW P k n).complex (numberedRefinedSurfaceMesh φ ν η) where
  vertexCell := ν.symm.trans (Equiv.cast (realizedRefinedPieceCW_cell P k n 0).symm)
  edgeCell := η.symm.trans (Equiv.cast (realizedRefinedPieceCW_cell P k n 1).symm)
  faceCell := φ.symm.trans (Equiv.cast (realizedRefinedPieceCW_cell P k n 2).symm)
  vertexPoint a := refinedCellVertexPoint (ν.symm a)
  edgeMap := numberedRefinedEdgeMap η
  faceMap q := refinedSimplexMap (φ.symm q)
  edgeCorner := numberedRefinedEdgeCorner ν η
  edgeEnds _ := rfl
  edgeVertex := numberedRefinedEdgeMap_vertex ν η
  faceVertex q i := Subtype.ext (numberedRefinedCorner_point ν (φ.symm q) i).symm
  edgeParameter q := numberedParameter η (φ.symm q)
  faceSide q := numberedParameter_side η (φ.symm q)
  vertexOpenCell a := by
    let i : refinedCellIndex P k n 0 := ν.symm a
    exact ((refinedCW_open_cast 0 i).trans (refinedCellMap_vertex_open i)).symm
  edgeOpenCell a := by
    let i : refinedCellIndex P k n 1 := η.symm a
    exact ((refinedCW_open_cast 1 i).trans (refinedCellMap_edge_open i)).symm
  faceOpenCell q := by
    let i : refinedCellIndex P k n 2 := φ.symm q
    exact ((refinedCW_open_cast 2 i).trans (refinedCellMap_face_open i)).symm
  edgeInjOn a := refinedSlotMap_injOn (refinedSlotRepresentative (η.symm a)).1
    (refinedSlotRepresentative (η.symm a)).2
  faceInjOn q := by
    intro t ht u _ he
    let S := φ.symm q
    apply (refinedSimplexChart S).injective
    exact refinedFace_open_fiber S ((refinedSimplexChart_open S t).mpr ht) _ he

theorem numberedRefinedCell_faceMap (φ : RefinedFace P k n ≃ Fin f)
    (ν : refinedVertexLabels P k n ≃ Fin v) (η : refinedEdgeLabels P k n ≃ Fin e) (q : Fin f) :
    (numberedRefinedCellRealization φ ν η).faceMap q = refinedSimplexMap (φ.symm q) := by
  rfl

theorem numberedRefinedCell_cuffTrace (φ : RefinedFace P k n ≃ Fin f)
    (ν : refinedVertexLabels P k n ≃ Fin v) (η : refinedEdgeLabels P k n ≃ Fin e)
    (b : Fin (P.core.boundaryCount k)) :
    (⋃ j, range (fun t : EdgeDomain =>
      ((numberedRefinedCellRealization φ ν η).edgeMap ((numberedRefinedCycle ν η b).edge j) t).val)) =
      boundary D (cuffLabel P k b).val := by
  let a := cuffLabel P k b
  let trace (i : Fin e) := Subtype.val '' range (numberedRefinedEdgeMap η i)
  have ht : ∀ i, trace (numberedCuffEdge η a i) = CutMeshExistRefinedCuffArcs.closedCuffSubedge i :=
    numberedCuffEdge_trace η trace (numberedRefinedEdgeMap_closed_trace η) a
  have hc := numberCycle_trace ν η a (numberedRefinedEnds ν η)
    (numberedCuffEdge_ends ν η _ (numberedRefined_faceJoins ν η) a)
    (Classical.choice (CutMeshExistRefinedSignedCycles.exists_refinedSignedBoundaryCycle P a.val n)) trace ht
  change (⋃ j, range (((Subtype.val : P.core.piece k → X.carrier) ∘
    numberedRefinedEdgeMap η ((numberedRefinedCycle ν η b).edge j)))) = _
  simp_rw [range_comp]
  exact hc

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNumberedRealization
