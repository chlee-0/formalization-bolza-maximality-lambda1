/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistFaceParameter
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotParameter
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSimplexSides
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistSimplexBoundary

open Set Convexity Model Geodesics
open CutMeshCellRealization CutMeshClosedFan CutMeshExistCorners CutMeshExistFaceParameter
open CutMeshExistSlotClosure CutMeshExistSlotParameter CutMeshEqualityPantsSimplexSides
open CutMeshFaceSlots CutMeshFanBases CutMeshPolygonMarks CutMeshTriangleCoordinates
open CutTopologyCuffAxes CutTopologyCuffCylinder ThinPartNativeHalfspaces
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

theorem fanSimplexMap_vertex (P : MarkedPolygonFamily A D x) (q : FanFace P) (i : Fin 3) :
    fanSimplexMap P q (StdSimplex.single i) = cornerImage P q i := by
  have h : fanSimplexChart P q (StdSimplex.single i) = cornerPoint P q i := by
    apply Subtype.ext
    apply coordinates_injective
    change coordinates (fanSimplexChart P q (StdSimplex.single i)).val =
      coordinates (faceCorner P q i)
    rw [fanSimplexChart_coordinates]
    fin_cases i <;> simp [StdSimplex.weights_single, Finsupp.single_apply, faceAffine, faceCorner]
  exact congrArg (closedFaceMap P q) h

private theorem side_weights (t : EdgeDomain) (i : Fin 3) :
    (StdSimplex.map (sideCorner i) t).weights i = 1 - t.weights 1 ∧
      (StdSimplex.map (sideCorner i) t).weights (i + 1) = t.weights 1 := by
  have h (j : Fin 2) : (StdSimplex.map (sideCorner i) t).weights (sideCorner i j) = t.weights j := by
    simp only [StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective (sideCorner_injective i)]
  have h0 : t.weights 0 = 1 - t.weights 1 := by linarith only [t.total_fin_two]
  refine ⟨?_, ?_⟩
  · simpa [sideCorner, h0] using h 0
  · simpa [sideCorner] using h 1

private theorem faceAffine_on_side (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (i : Fin 3) (t : EdgeDomain) :
    let s := StdSimplex.map (sideCorner i) t
    faceAffine (P.center q.1).val (baseLeft q.2) (baseRight q.2) (s.weights 1, s.weights 2) =
      (1 - t.weights 1) • coordinates (faceCorner P q i) +
        t.weights 1 • coordinates (faceCorner P q (i + 1)) := by
  dsimp only
  have hz := side_weight_zero i t
  obtain ⟨h0, h1⟩ := side_weights t i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases hi with rfl | rfl | rfl
  · change (StdSimplex.map (sideCorner 0) t).weights 1 = t.weights 1 at h1
    change (StdSimplex.map (sideCorner 0) t).weights 2 = 0 at hz
    rw [h1, hz]
    change _ = (1 - t.weights 1) • coordinates (P.center q.1).val +
      t.weights 1 • coordinates (baseLeft q.2)
    simp [faceAffine]
  · change (StdSimplex.map (sideCorner 1) t).weights 1 = 1 - t.weights 1 at h0
    change (StdSimplex.map (sideCorner 1) t).weights 2 = t.weights 1 at h1
    rw [h0, h1]
    change _ = (1 - t.weights 1) • coordinates (baseLeft q.2) +
      t.weights 1 • coordinates (baseRight q.2)
    have hs : 1 - (1 - t.weights 1) - t.weights 1 = 0 := by ring
    simp [faceAffine, hs]
  · change (StdSimplex.map (sideCorner 2) t).weights 2 = 1 - t.weights 1 at h0
    change (StdSimplex.map (sideCorner 2) t).weights 1 = 0 at hz
    rw [h0, hz]
    change _ = (1 - t.weights 1) • coordinates (baseRight q.2) +
      t.weights 1 • coordinates (P.center q.1).val
    have hs : 1 - (1 - t.weights 1) = t.weights 1 := by ring
    simp [faceAffine, hs, add_comm]

/-- Restricting a face map to a simplex side gives its literal slot map. -/
theorem fanSimplexMap_side (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (i : Fin 3) (t : EdgeDomain) :
    fanSimplexMap P q (StdSimplex.map (sideCorner i) t) = fanSlotMap P q i t := by
  have h : fanSimplexChart P q (StdSimplex.map (sideCorner i) t) = slotPoint P q i t := by
    apply Subtype.ext
    apply coordinates_injective
    change coordinates (fanSimplexChart P q (StdSimplex.map (sideCorner i) t)).val =
      coordinates (slotChart P q i t).val
    rw [fanSimplexChart_coordinates, slotChart_coordinates]
    exact faceAffine_on_side P q i t
  exact congrArg (closedFaceMap P q) h

theorem fanSlotMap_vertex (P : MarkedPolygonFamily A D x) (q : FanFace P) (i : Fin 3) (j : Fin 2) :
    fanSlotMap P q i (StdSimplex.single j) = cornerImage P q (sideCorner i j) := by
  rw [← fanSimplexMap_side, StdSimplex.map_single, fanSimplexMap_vertex]

/-- The entire rim of a face attaches to its three actual closed slots. -/
theorem fanSimplexMap_boundary (P : MarkedPolygonFamily A D x) (q : FanFace P) :
    fanSimplexMap P q '' (positiveWeights : Set FaceDomain)ᶜ = ⋃ i, closedSlotImage P q i := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases face_positive_or_side t with h | ⟨i, s, rfl⟩
    · exact (ht h).elim
    · apply mem_iUnion.mpr
      refine ⟨i, ?_⟩
      change fanSimplexMap P q (StdSimplex.map (sideCorner i) s) ∈ closedSlotImage P q i
      rw [fanSimplexMap_side, ← fanSlotMap_range]
      exact mem_range_self s
  · intro hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    change y ∈ closedSlotImage P q i at hi
    rw [← fanSlotMap_range] at hi
    obtain ⟨s, rfl⟩ := hi
    refine ⟨StdSimplex.map (sideCorner i) s, ?_, fanSimplexMap_side P q i s⟩
    intro ht
    have hz : 0 < (StdSimplex.map (sideCorner i) s).weights (i + 2) := ht (i + 2)
    rw [side_weight_zero] at hz
    exact (lt_irrefl 0) hz

end Bolza.PaperSkeleton.BersDraft.CutMeshExistSimplexBoundary
