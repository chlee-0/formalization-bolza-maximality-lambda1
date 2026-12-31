/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedSimplexSides
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedFaceLabels
public import Bolza.PaperSkeleton.BersDraft.CutTopologyCWInputs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedCWCells

open Set Topology Model Geodesics Convexity
open CutMeshCellRealization CutMeshClosedFan CutMeshPolygonMarks
open CutMeshExistCharacteristic CutMeshExistRefinedCharacteristic CutMeshExistRefinedFaces
open CutMeshExistRefinedFaceLabels
open CutMeshExistSlotParameter CutMeshExistSlotReparametrization
open CutMeshEqualityPantsEdgeInterval CutMeshEqualityPantsRefinedCWStrata
open CutMeshEqualityPantsNativeEdgeSupport CutMeshEqualityPantsNativeRefinementBoundary
open CutMeshEqualityPantsNativeSideConverse CutMeshEqualityPantsRefinedSimplexSides
open CutMeshTriangleBoundary CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}
variable {P : MarkedPolygonFamily A D x} {k : Fin P.core.count} {n : ℕ}

abbrev openSlotTrace (S : RefinedFace P k n) (i : Fin 3) : Set X.carrier :=
  refinedOpenEdgeImage S i

private theorem edgeChart_open (S : RefinedFace P k n) {a b : ℍ}
    (he : s(a, b) ∈ triangleEdges S.2.val) (t : EdgeDomain) :
    (refinedEdgeChart S he t).val ∈ openSpoke a b ↔ t ∈ positiveWeights := by
  change (spokeChart a b (edge_end_ne S.2.val (refinedFace_det_ne S) he)
    (edgeInterval t)).val ∈ openSpoke a b ↔ t ∈ positiveWeights
  rw [(spokeChart_open a b _ (edgeInterval t)), edgeInterval_val]
  change (0 < t.weights 1 ∧ t.weights 1 < 1) ↔ ∀ j, 0 < t.weights j
  constructor
  · intro h j
    fin_cases j
    · change 0 < t.weights 0
      linarith only [h.2, t.total_fin_two]
    · exact h.1
  · intro h
    exact ⟨h 1, by linarith only [h 0, t.total_fin_two]⟩

theorem refinedSlotMap_open_trace (S : RefinedFace P k n) (i : Fin 3) :
    refinedSlotMap S i '' positiveWeights =
      (Subtype.val : P.core.piece k → X.carrier) ⁻¹' openSlotTrace S i := by
  let he := cyclicSlot_mem S.2.val i
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨parentPoint S (refinedEdgePoint S he t), (edgeChart_open S he t).mpr ht, rfl⟩
  · rintro ⟨u, hu, huy⟩
    have hw := openSpoke_subset_spoke _ _ hu
    obtain ⟨t, ht⟩ := (refinedEdgeChart S he).surjective ⟨u.val, hw⟩
    have ht' : (refinedEdgeChart S he t).val = u.val := congrArg Subtype.val ht
    have hu' : parentPoint S (refinedEdgePoint S he t) = u := Subtype.ext ht'
    exact ⟨t, (edgeChart_open S he t).mp (ht'.symm ▸ hu),
      Subtype.ext ((congrArg (closedFaceMap P S.1.val) hu').trans huy)⟩

theorem closure_refinedSlotMap_open (S : RefinedFace P k n) (i : Fin 3) :
    closure (refinedSlotMap S i '' positiveWeights) = range (refinedSlotMap S i) := by
  apply subset_antisymm
  · exact closure_minimal (image_subset_range _ _) (isCompact_range (refinedSlotMap S i).continuous).isClosed
  · rintro y ⟨t, rfl⟩
    exact image_closure_subset_closure_image (refinedSlotMap S i).continuous
      (mem_image_of_mem _ (edgePositive_dense t))

/-- The zero-cells are actual cut points, the one-cells are actual
open traces, and the two-cells are the realized descendant faces. -/
def refinedCellIndex (P : MarkedPolygonFamily A D x) (k : Fin P.core.count) (n : ℕ) : ℕ → Type
  | 0 => refinedVertexLabels P k n
  | 1 => refinedEdgeLabels P k n
  | 2 => RefinedFace P k n
  | _ + 3 => Empty

theorem refinedCellIndex_finite (P : MarkedPolygonFamily A D x) (k : Fin P.core.count) (n d : ℕ) :
    Finite (refinedCellIndex P k n d) := by
  letI facesFinite := refinedFace_finite P k n
  rcases d with _ | _ | _ | d
  · exact (refinedVertexLabels_finite P k n).to_subtype
  · exact (refinedEdgeLabels_finite P k n).to_subtype
  · exact facesFinite
  · exact inferInstanceAs (Finite Empty)

def refinedCellVertexPoint (v : refinedCellIndex P k n 0) : P.core.piece k := by
  refine ⟨v.val, ?_⟩
  obtain ⟨⟨S, i⟩, h⟩ := v.property
  change (refinedSimplexMap S (StdSimplex.single i)).val = v.val at h
  rw [← h]
  exact (refinedSimplexMap S (StdSimplex.single i)).property

def refinedSlotLabel (S : RefinedFace P k n) (i : Fin 3) : refinedCellIndex P k n 1 :=
  ⟨openSlotTrace S i, mem_range_self (S, i)⟩

def refinedSlotRepresentative (e : refinedCellIndex P k n 1) : RefinedFace P k n × Fin 3 :=
  Classical.choose e.property

theorem refinedSlotRepresentative_trace (e : refinedCellIndex P k n 1) :
    openSlotTrace (refinedSlotRepresentative e).1 (refinedSlotRepresentative e).2 = e.val :=
  Classical.choose_spec e.property

def refinedCWEdgeMap (e : refinedCellIndex P k n 1) : C(EdgeDomain, P.core.piece k) :=
  refinedSlotMap (refinedSlotRepresentative e).1 (refinedSlotRepresentative e).2

theorem refinedCWEdgeMap_open_trace (e : refinedCellIndex P k n 1) :
    refinedCWEdgeMap e '' positiveWeights = (Subtype.val : P.core.piece k → X.carrier) ⁻¹' e.val := by
  unfold refinedCWEdgeMap
  rw [refinedSlotMap_open_trace, refinedSlotRepresentative_trace]

theorem refinedCWEdgeMap_slot_range (S : RefinedFace P k n) (i : Fin 3) :
    range (refinedCWEdgeMap (refinedSlotLabel S i)) = range (refinedSlotMap S i) := by
  unfold refinedCWEdgeMap
  rw [← closure_refinedSlotMap_open, ← closure_refinedSlotMap_open,
    refinedSlotMap_open_trace, refinedSlotMap_open_trace, refinedSlotRepresentative_trace] <;> rfl

def refinedCWEdgeCharacteristic (e : refinedCellIndex P k n 1) :
    Characteristic 1 (refinedCWEdgeMap e '' positiveWeights) (range (refinedCWEdgeMap e))
      (refinedCWEdgeMap e '' positiveWeightsᶜ) :=
  Classical.choice (exists_refinedEdgeCharacteristic (refinedSlotRepresentative e).1
    (cyclicSlot_mem (refinedSlotRepresentative e).1.2.val (refinedSlotRepresentative e).2))

def refinedCWFaceCharacteristic (S : RefinedFace P k n) :
    Characteristic 2 (refinedSimplexMap S '' positiveWeights) (range (refinedSimplexMap S))
      (refinedSimplexMap S '' positiveWeightsᶜ) :=
  Classical.choice (exists_refinedFaceCharacteristic S)

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedCWCells
