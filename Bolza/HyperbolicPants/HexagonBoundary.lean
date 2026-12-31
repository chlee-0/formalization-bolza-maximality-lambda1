/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.BoundaryCycle
public import Bolza.HyperbolicPants.HexagonDisk
import Bolza.HyperbolicPolygons.FanOverlap
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPants.HexagonBoundary
open scoped UpperHalfPlane
open Set Function HyperbolicPants.HexagonDisk
open HyperbolicPants.Gluing HyperbolicPolygons.Hexagon HyperbolicPolygons.FanCoordinates
open HyperbolicPolygons.FanOverlap
open ThinPartNativeHalfspaces ThinPartFanMeasure
open ThinPartFermi (Plane)

private def arcPoint (H : RightAngledHexagon) (i : Fin 6) (t : unitInterval) : ℍ :=
  pathPoint (H.vertex i) (H.vertex (i + 1)) t

private theorem arcPoint_mem (H : RightAngledHexagon) (i : Fin 6) (t : unitInterval) :
    arcPoint H i t ∈ H.side i :=
  show arcPoint H i t ∈ spoke (H.vertex i) (H.vertex (i + 1)) by
    rw [spoke_eq_range]
    exact mem_range_self t

private theorem vertex_frontier (H : RightAngledHexagon) (i : Fin 6) :
    coordinates (H.vertex i) ∈ frontier (polygon H) := by
  rw [polygon_frontier]
  exact mem_iUnion.mpr ⟨i, H.vertex i, vertex_mem_side_start H i, rfl⟩

private def vertex (H : RightAngledHexagon) (i : Fin 6) : frontier (polygon H) :=
  ⟨coordinates (H.vertex i), vertex_frontier H i⟩

private def arc (H : RightAngledHexagon) (i : Fin 6) (t : unitInterval) : frontier (polygon H) :=
  ⟨coordinates (arcPoint H i t), by
    rw [polygon_frontier]
    exact mem_iUnion.mpr ⟨i, arcPoint H i t, arcPoint_mem H i t, rfl⟩⟩

private theorem arc_start (H : RightAngledHexagon) (i : Fin 6) : arc H i 0 = vertex H i :=
  Subtype.ext (congrArg coordinates (pathPoint_start (H.vertex i) (H.vertex (i + 1))))

private theorem arc_finish (H : RightAngledHexagon) (i : Fin 6) :
    arc H i 1 = vertex H (i + 1) :=
  Subtype.ext (congrArg coordinates (pathPoint_end (H.vertex i) (H.vertex (i + 1))))

private theorem arc_injective (H : RightAngledHexagon) (i : Fin 6) : Injective (arc H i) := by
  intro t u h
  have he := congrArg (fun p : frontier (polygon H) => p.val) h
  change coordinates (arcPoint H i t) = coordinates (arcPoint H i u) at he
  have hn : coordinates (H.vertex i) ≠ coordinates (H.vertex (i + 1)) :=
    fun h => (H.length_pos i).ne' (dist_eq_zero.mpr (coordinates_injective h))
  apply Subtype.ext
  apply AffineMap.lineMap_injective ℝ hn
  simpa only [arcPoint, coordinates_pathPoint, AffineMap.lineMap_apply_module] using he

private theorem arc_cross (H : RightAngledHexagon) {i j : Fin 6} {t u : unitInterval}
    (hij : i ≠ j) (h : arc H i t = arc H j u) : t = 0 ∨ t = 1 := by
  have he := congrArg (fun p : frontier (polygon H) => p.val) h
  have he' : arcPoint H i t = arcPoint H j u := coordinates_injective he
  have hs : affineScore (H.line j) (coordinates (arcPoint H i t)) = 0 := by
    rw [he']
    exact score_on_side H j (arcPoint_mem H j u)
  rcases spoke_endpoint_of_zero_score H i j (Ne.symm hij) (arcPoint_mem H i t) hs with h₀ | h₁
  · refine Or.inl (arc_injective H i ?_)
    rw [arc_start]
    exact Subtype.ext (congrArg coordinates h₀)
  · refine Or.inr (arc_injective H i ?_)
    rw [arc_finish]
    exact Subtype.ext (congrArg coordinates h₁)

private theorem mem_arc_image (H : RightAngledHexagon) (i : Fin 6)
    (p : frontier (polygon H)) :
    p.val ∈ coordinates '' H.side i ↔ ∃ t, arc H i t = p := by
  constructor
  · rintro ⟨z, hz, he⟩
    change z ∈ spoke (H.vertex i) (H.vertex (i + 1)) at hz
    rw [spoke_eq_range] at hz
    obtain ⟨t, rfl⟩ := hz
    exact ⟨t, Subtype.ext he⟩
  · rintro ⟨t, rfl⟩
    exact ⟨arcPoint H i t, arcPoint_mem H i t, rfl⟩

/-- The hexagon's six geometric sides, ordered by its vertex labels. -/
@[no_expose] def cycle (H : RightAngledHexagon) : BoundaryCycle.Cycle (frontier (polygon H)) where
  vertex := vertex H
  edge := arc H
  start := arc_start H
  finish := arc_finish H
  vertex_injective := by
    intro i j h
    have he := congrArg (fun p : frontier (polygon H) => p.val) h
    exact H.injective_vertex (coordinates_injective he)
  edge_injective := arc_injective H
  edge_continuous := fun i =>
    (coordinates_continuous.comp (pathPoint_continuous (H.vertex i) (H.vertex (i + 1)))).subtype_mk _
  cover := by
    intro p
    have h : p.val ∈ ⋃ i, coordinates '' H.side i :=
      (congrArg (fun s : Set Plane => p.val ∈ s) (polygon_frontier H)).mp p.property
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    obtain ⟨t, ht⟩ := (mem_arc_image H i p).mp hi
    exact ⟨i, t, ht⟩
  cross := arc_cross H

theorem mem_cycle_edge (H : RightAngledHexagon) (i : Fin 6) (p : frontier (polygon H)) :
    p.val ∈ coordinates '' H.side i ↔ ∃ t : unitInterval, (cycle H).edge i t = p :=
  mem_arc_image H i p

theorem piecePolygon_val (H : RightAngledHexagon) (p : Piece H) :
    (piecePolygon H p).val = coordinates p.val := rfl

end Bolza.HyperbolicPants.HexagonBoundary
