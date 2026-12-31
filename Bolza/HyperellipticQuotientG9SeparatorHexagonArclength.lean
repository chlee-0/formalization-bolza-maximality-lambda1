/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.HexagonBoundary
public import Bolza.HyperbolicPants.CuffPath
import all Bolza.HyperbolicPants.HexagonBoundary
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorHexagonArclength

open Set Function Topology
open HyperbolicPants.Gluing HyperbolicPants.Segments HyperbolicPants.HexagonDisk
open HyperbolicPolygons.Hexagon
open ThinPartNativeHalfspaces (coordinates coordinates_injective coordinates_continuous
  pathPoint pathPoint_start pathPoint_end)

/-- A side traversed at constant hyperbolic speed. -/
def segment (H : RightAngledHexagon) (i : Fin 6) (t : unitInterval) : Piece H :=
  segmentPoint H ⟨H.vertex i, vertex_mem_region H i⟩
    ⟨H.vertex (i + 1), vertex_mem_region H (i + 1)⟩ t

private theorem segment_mem (H : RightAngledHexagon) (i : Fin 6) (t : unitInterval) :
    (segment H i t).val ∈ H.side i := segmentPoint_mem H _ _ t

theorem segment_cuff (H : RightAngledHexagon) (i : Fin 3) (t : unitInterval) :
    segment H (cuffIndex i) t = HyperbolicPants.CuffPath.half H i t := rfl

private def arc (H : RightAngledHexagon) (i : Fin 6) (t : unitInterval) :
    frontier (polygon H) :=
  ⟨coordinates (segment H i t).val, by
    rw [polygon_frontier]
    exact mem_iUnion.mpr ⟨i, _, segment_mem H i t, rfl⟩⟩

private theorem arc_continuous (H : RightAngledHexagon) (i : Fin 6) :
    Continuous (arc H i) :=
  (coordinates_continuous.comp (continuous_subtypeVal.comp
    (segmentPoint_continuous H _ _))).subtype_mk _

private theorem arc_injective (H : RightAngledHexagon) (i : Fin 6) : Injective (arc H i) := by
  intro t u h
  have he : segment H i t = segment H i u :=
    Subtype.ext (coordinates_injective (congrArg Subtype.val h))
  have hd := segmentPoint_dist H ⟨H.vertex i, vertex_mem_region H i⟩
    ⟨H.vertex (i + 1), vertex_mem_region H (i + 1)⟩ t u
  change dist (segment H i t) (segment H i u) =
    H.length i * |t.val - u.val| at hd
  rw [he, dist_self] at hd
  have hz := (mul_eq_zero.mp hd.symm).resolve_left (H.length_pos i).ne'
  exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp hz))

private theorem arc_zero_val (H : RightAngledHexagon) (i : Fin 6) :
    (arc H i 0).val = coordinates (H.vertex i) := by
  change coordinates (segmentPoint H ⟨H.vertex i, vertex_mem_region H i⟩
    ⟨H.vertex (i + 1), vertex_mem_region H (i + 1)⟩ 0).val = _
  rw [segmentPoint_zero]

private theorem arc_one_val (H : RightAngledHexagon) (i : Fin 6) :
    (arc H i 1).val = coordinates (H.vertex (i + 1)) := by
  change coordinates (segmentPoint H ⟨H.vertex i, vertex_mem_region H i⟩
    ⟨H.vertex (i + 1), vertex_mem_region H (i + 1)⟩ 1).val = _
  rw [segmentPoint_one]

private theorem old_arc_zero_val (H : RightAngledHexagon) (i : Fin 6) :
    ((HyperbolicPants.HexagonBoundary.cycle H).edge i 0).val =
      coordinates (H.vertex i) := by
  change coordinates (pathPoint (H.vertex i) (H.vertex (i + 1)) 0) = _
  exact congrArg coordinates (pathPoint_start _ _)

private theorem old_arc_one_val (H : RightAngledHexagon) (i : Fin 6) :
    ((HyperbolicPants.HexagonBoundary.cycle H).edge i 1).val =
      coordinates (H.vertex (i + 1)) := by
  change coordinates (pathPoint (H.vertex i) (H.vertex (i + 1)) 1) = _
  exact congrArg coordinates (pathPoint_end _ _)

private theorem arc_subset (H : RightAngledHexagon) (i : Fin 6) :
    range (arc H i) ⊆ range ((HyperbolicPants.HexagonBoundary.cycle H).edge i) := by
  rintro _ ⟨t, rfl⟩
  exact (HyperbolicPants.HexagonBoundary.mem_cycle_edge H i (arc H i t)).mp
    ⟨_, segment_mem H i t, rfl⟩

private theorem arc_range (H : RightAngledHexagon) (i : Fin 6) :
    range (arc H i) = range ((HyperbolicPants.HexagonBoundary.cycle H).edge i) := by
  let d := HyperbolicPants.HexagonBoundary.cycle H
  let E := ((d.edge_continuous i).isClosedEmbedding (d.edge_injective i)).isEmbedding.toHomeomorph
  let f : unitInterval → unitInterval := fun t => E.symm ⟨arc H i t, arc_subset H i (mem_range_self t)⟩
  have hfc : Continuous f := E.symm.continuous.comp ((arc_continuous H i).subtype_mk _)
  have hf (t : unitInterval) : d.edge i (f t) = arc H i t :=
    congrArg Subtype.val (E.apply_symm_apply ⟨arc H i t, arc_subset H i (mem_range_self t)⟩)
  have h0 : f 0 = 0 := d.edge_injective i ((hf 0).trans
    (Subtype.ext ((arc_zero_val H i).trans (old_arc_zero_val H i).symm)))
  have h1 : f 1 = 1 := d.edge_injective i ((hf 1).trans
    (Subtype.ext ((arc_one_val H i).trans (old_arc_one_val H i).symm)))
  have hsurj : Surjective f := by
    intro t
    have hsub := intermediate_value_Icc (show (0 : unitInterval) ≤ 1 from bot_le)
      hfc.continuousOn
    rw [h0, h1] at hsub
    obtain ⟨u, _, hu⟩ := hsub (show t ∈ Icc (0 : unitInterval) 1 from ⟨bot_le, le_top⟩)
    exact ⟨u, hu⟩
  apply (arc_subset H i).antisymm
  rintro _ ⟨t, rfl⟩
  obtain ⟨u, rfl⟩ := hsurj t
  exact ⟨u, (hf u).symm⟩

private theorem arclength_cross (H : RightAngledHexagon) {i j : Fin 6}
    {t u : unitInterval} (hij : i ≠ j) (h : arc H i t = arc H j u) :
    t = 0 ∨ t = 1 := by
  let d := HyperbolicPants.HexagonBoundary.cycle H
  obtain ⟨s, hs⟩ := arc_subset H i (mem_range_self t)
  obtain ⟨v, hv⟩ := arc_subset H j (mem_range_self u)
  rcases d.cross hij (hs.trans (h.trans hv.symm)) with rfl | rfl
  · exact Or.inl (arc_injective H i (Subtype.ext
      ((congrArg Subtype.val hs).symm.trans
        ((old_arc_zero_val H i).trans (arc_zero_val H i).symm))))
  · exact Or.inr (arc_injective H i (Subtype.ext
      ((congrArg Subtype.val hs).symm.trans
        ((old_arc_one_val H i).trans (arc_one_val H i).symm))))

/-- The native boundary cycle uses the parameters of the actual cuff
paths. It has the same exact side supports as the polygon cycle. -/
@[no_expose] def arclengthCycle (H : RightAngledHexagon) :
    HyperbolicPants.BoundaryCycle.Cycle (frontier (polygon H)) where
  vertex i := arc H i 0
  edge := arc H
  start _ := rfl
  finish i := Subtype.ext ((arc_one_val H i).trans (arc_zero_val H (i + 1)).symm)
  vertex_injective := by
    intro i j h
    have he := congrArg Subtype.val h
    change (arc H i 0).val = (arc H j 0).val at he
    rw [arc_zero_val, arc_zero_val] at he
    exact H.injective_vertex (coordinates_injective he)
  edge_injective := arc_injective H
  edge_continuous := arc_continuous H
  cover x := by
    obtain ⟨i, t, ht⟩ := (HyperbolicPants.HexagonBoundary.cycle H).cover x
    have hm : x ∈ range (arc H i) := (arc_range H i).symm ▸ ⟨t, ht⟩
    obtain ⟨s, hs⟩ := hm
    exact ⟨i, s, hs⟩
  cross := arclength_cross H

theorem arclengthCycle_val (H : RightAngledHexagon) (i : Fin 6) (t : unitInterval) :
    ((arclengthCycle H).edge i t).val = coordinates (segment H i t).val := by
  unfold arclengthCycle arc
  rfl

theorem arclengthCycle_side (H : RightAngledHexagon) (i : Fin 6) (p : frontier (polygon H)) :
    p.val ∈ coordinates '' H.side i ↔ ∃ t : unitInterval, (arclengthCycle H).edge i t = p := by
  rw [HyperbolicPants.HexagonBoundary.mem_cycle_edge]
  change p ∈ range ((HyperbolicPants.HexagonBoundary.cycle H).edge i) ↔ p ∈ range (arc H i)
  rw [arc_range]

end Bolza.HyperellipticQuotientG9SeparatorHexagonArclength
