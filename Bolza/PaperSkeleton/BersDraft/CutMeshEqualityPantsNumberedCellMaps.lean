/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedSlotParameter
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNumberedCellMaps

open Set Topology Model Geodesics Convexity
open CutMeshCellRealization CutMeshClosedFan CutMeshPolygonMarks
open CutMeshExistNumberedCuffCycles CutMeshExistRefinedFaces
open CutMeshExistRefinedCharacteristic CutMeshExistRefinedFaceLabels
open CutMeshEqualityPantsEdgeInterval CutMeshEqualityPantsRefinedCWCells
open CutMeshEqualityPantsRefinedCWStrata CutMeshEqualityPantsRefinedSimplexSides
open CutMeshEqualityPantsRefinedSlotParameter
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}
variable {P : MarkedPolygonFamily A D x} {k : Fin P.core.count} {n v e : ℕ}

def numberedRefinedEdgeMap (η : refinedEdgeLabels P k n ≃ Fin e) (a : Fin e) :
    C(EdgeDomain, P.core.piece k) :=
  refinedCWEdgeMap (η.symm a)

def numberedRefinedEdgeCorner (ν : refinedVertexLabels P k n ≃ Fin v)
    (η : refinedEdgeLabels P k n ≃ Fin e) (a : Fin e) (j : Fin 2) : Fin v :=
  let p := refinedSlotRepresentative (η.symm a)
  numberedRefinedCorner ν p.1 (sideCorner p.2 j)

def numberedRefinedEnds (ν : refinedVertexLabels P k n ≃ Fin v)
    (η : refinedEdgeLabels P k n ≃ Fin e) (a : Fin e) : Sym2 (Fin v) :=
  s(numberedRefinedEdgeCorner ν η a 0, numberedRefinedEdgeCorner ν η a 1)

theorem numberedRefinedEdgeMap_vertex (ν : refinedVertexLabels P k n ≃ Fin v)
    (η : refinedEdgeLabels P k n ≃ Fin e) (a : Fin e) (j : Fin 2) :
    numberedRefinedEdgeMap η a (StdSimplex.single j) =
      refinedCellVertexPoint (ν.symm (numberedRefinedEdgeCorner ν η a j)) := by
  let p := refinedSlotRepresentative (η.symm a)
  exact (refinedSlotMap_vertex p.1 p.2 j).trans (Subtype.ext
    (numberedRefinedCorner_point ν p.1 (sideCorner p.2 j)).symm)

/-- The numbered face-side map attaches through the common closed
parameter of the numbered edge. -/
theorem exists_numberedRefinedSideParameter (η : refinedEdgeLabels P k n ≃ Fin e)
    (S : RefinedFace P k n) (i : Fin 3) :
    ∃ E : EdgeDomain ≃ₜ EdgeDomain, ∀ t,
      refinedSimplexMap S (StdSimplex.map (sideCorner i) t) =
        numberedRefinedEdgeMap η (numberedRefinedSide η S i) (E t) := by
  let a := refinedSlotLabel S i
  let p := refinedSlotRepresentative a
  have he : refinedOpenEdgeImage S i = refinedOpenEdgeImage p.1 p.2 :=
    (refinedSlotRepresentative_trace a).symm
  obtain ⟨E, hE⟩ := exists_refinedSlotParameter S p.1 i p.2 he
  refine ⟨E, fun t => (refinedSimplexMap_side S i t).trans ((hE t).trans ?_)⟩
  exact congrArg (fun b : refinedEdgeLabels P k n => refinedCWEdgeMap b (E t))
    (η.symm_apply_apply a).symm

private theorem edge_parameter_orientation (E : EdgeDomain ≃ₜ EdgeDomain) :
    (E (StdSimplex.single 0) = StdSimplex.single 0 ∧ E (StdSimplex.single 1) = StdSimplex.single 1) ∨
      (E (StdSimplex.single 0) = StdSimplex.single 1 ∧ E (StdSimplex.single 1) = StdSimplex.single 0) := by
  obtain ⟨i, hi⟩ := edge_homeomorph_vertex E 0
  obtain ⟨j, hj⟩ := edge_homeomorph_vertex E 1
  have hne : i ≠ j := by
    intro he
    have h := hi.trans ((congrArg (StdSimplex.single (R := ℝ) (X := Fin 2)) he).trans hj.symm)
    exact (zero_ne_one : (0 : Fin 2) ≠ 1) (StdSimplex.single_injective (E.injective h))
  fin_cases i <;> fin_cases j <;> first
    | exact (hne rfl).elim
    | exact Or.inl ⟨hi, hj⟩
    | exact Or.inr ⟨hi, hj⟩

theorem numberedRefined_faceJoins (ν : refinedVertexLabels P k n ≃ Fin v)
    (η : refinedEdgeLabels P k n ≃ Fin e) (S : RefinedFace P k n) (i : Fin 3) :
    numberedRefinedEnds ν η (numberedRefinedSide η S i) =
      s(numberedRefinedCorner ν S i, numberedRefinedCorner ν S (i + 1)) := by
  let a := numberedRefinedSide η S i
  obtain ⟨E, hE⟩ := exists_numberedRefinedSideParameter η S i
  have hcorner (j l : Fin 2) (he : E (StdSimplex.single j) = StdSimplex.single l) :
      numberedRefinedCorner ν S (sideCorner i j) = numberedRefinedEdgeCorner ν η a l := by
    have h := hE (StdSimplex.single j)
    rw [StdSimplex.map_single, he, numberedRefinedEdgeMap_vertex ν] at h
    exact ν.symm.injective (Subtype.ext
      ((numberedRefinedCorner_point ν S (sideCorner i j)).trans
        (congrArg (fun p : P.core.piece k => p.val) h)))
  change s(numberedRefinedEdgeCorner ν η a 0, numberedRefinedEdgeCorner ν η a 1) =
    s(numberedRefinedCorner ν S (sideCorner i 0), numberedRefinedCorner ν S (sideCorner i 1))
  rcases edge_parameter_orientation E with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · rw [← hcorner 0 0 h₀, ← hcorner 1 1 h₁]
  · rw [← hcorner 1 0 h₁, ← hcorner 0 1 h₀]
    exact Sym2.eq_swap

theorem refinedSlotMap_closed_trace (S : RefinedFace P k n) (i : Fin 3) :
    Subtype.val '' range (refinedSlotMap S i) = refinedClosedEdgeImage S i := by
  let h := cyclicSlot_mem S.2.val i
  ext y
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨parentPoint S (refinedEdgePoint S h t), (refinedEdgeChart S h t).property, rfl⟩
  · rintro ⟨u, hu, huy⟩
    obtain ⟨t, ht⟩ := (refinedEdgeChart S h).surjective ⟨u.val, hu⟩
    have ht' : (refinedEdgeChart S h t).val = u.val := congrArg Subtype.val ht
    have he : parentPoint S (refinedEdgePoint S h t) = u := Subtype.ext ht'
    exact ⟨refinedSlotMap S i t, mem_range_self t,
      (congrArg (closedFaceMap P S.1.val) he).trans huy⟩

theorem numberedRefinedEdgeMap_closed_trace (η : refinedEdgeLabels P k n ≃ Fin e)
    (S : RefinedFace P k n) (i : Fin 3) :
    Subtype.val '' range (numberedRefinedEdgeMap η (numberedRefinedSide η S i)) =
      refinedClosedEdgeImage S i := by
  let a : refinedEdgeLabels P k n := refinedSlotLabel S i
  have he : η.symm (numberedRefinedSide η S i) = a := η.symm_apply_apply a
  calc
    Subtype.val '' range (numberedRefinedEdgeMap η (numberedRefinedSide η S i)) =
        Subtype.val '' range (refinedCWEdgeMap a) :=
      congrArg (fun b : refinedEdgeLabels P k n => Subtype.val '' range (refinedCWEdgeMap b)) he
    _ = Subtype.val '' range (refinedSlotMap S i) :=
      congrArg (fun s : Set (P.core.piece k) => Subtype.val '' s) (refinedCWEdgeMap_slot_range S i)
    _ = refinedClosedEdgeImage S i := refinedSlotMap_closed_trace S i

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNumberedCellMaps
