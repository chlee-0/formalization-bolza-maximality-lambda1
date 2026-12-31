/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorFlatSeams
public import Bolza.HyperellipticQuotientG9SeparatorHexagonArclength
import Bolza.HyperbolicPants.BoundaryDiskTransport
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorMarkedPiece

open Set Metric
open HyperbolicPants.Gluing HyperbolicPants.HexagonDisk HyperbolicPolygons.Hexagon
open HyperbolicPants.BoundaryDiskTransport
open HyperbolicPants.HexagonBoundary (piecePolygon_val)
open Bolza.ThinPartNativeHalfspaces (coordinates coordinates_injective)
open HyperellipticQuotientG9SeparatorFlatBoundary (side cycle cycle_edge_val)
open ThinPartFermi (Plane)
open HyperellipticQuotientG9SeparatorHalfRectangle (flatHalf)
open HyperellipticQuotientG9SeparatorFlatSeams
open HyperellipticQuotientG9SeparatorHexagonArclength

private theorem flat_disk :
    ∃ e : Plane ≃ₜ Plane, e '' flatHalf = closedBall 0 1 ∧
      e '' frontier flatHalf = sphere 0 1 := by
  have hconv : Convex ℝ flatHalf := (convex_Icc _ _).prod (convex_Icc _ _)
  have hne : (interior flatHalf).Nonempty := by
    rw [flatHalf, interior_prod_eq, interior_Icc, interior_Icc]
    exact ⟨(1, 1 / 2), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hc : IsCompact flatHalf := isCompact_Icc.prod isCompact_Icc
  obtain ⟨e, _, h, hf⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hne hc.isBounded
  rw [hc.isClosed.closure_eq] at h
  exact ⟨e, h, hf⟩

private theorem piece_seam_iff (H : RightAngledHexagon) (p : Piece H) :
    p ∈ seamSet H ↔ ∃ (i : Fin 3) (t : unitInterval), segment H (seamIndex i) t = p := by
  change p.val ∈ ⋃ i : Fin 3, H.side (seamIndex i) ↔ _
  constructor
  · intro hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    have hf : coordinates p.val ∈ frontier (polygon H) := by
      rw [polygon_frontier]
      exact mem_iUnion.mpr ⟨seamIndex i, p.val, hi, rfl⟩
    obtain ⟨t, ht⟩ := (arclengthCycle_side H (seamIndex i) ⟨coordinates p.val, hf⟩).mp
      ⟨p.val, hi, rfl⟩
    have he : coordinates (segment H (seamIndex i) t).val = coordinates p.val :=
      ((arclengthCycle_val H (seamIndex i) t).symm.trans (congrArg Subtype.val ht))
    exact ⟨i, t, Subtype.ext (coordinates_injective he)⟩
  · rintro ⟨i, t, rfl⟩
    have hm := (arclengthCycle_side H (seamIndex i) ((arclengthCycle H).edge (seamIndex i) t)).mpr
      ⟨t, rfl⟩
    obtain ⟨z, hz, he⟩ := hm
    rw [arclengthCycle_val] at he
    exact mem_iUnion.mpr ⟨i, coordinates_injective he ▸ hz⟩

/-- Compare a native hexagon to the flat half, with every side
parametrized by its native constant-speed segment. -/
theorem exists_marked_piece (H : RightAngledHexagon) :
    ∃ E : Piece H ≃ₜ flatHalf,
      (∀ i t, (E (segment H i t)).val = side i t) ∧
      (∀ p, p ∈ seamSet H ↔
        (((E p).val.2 = 0 ∧ (1 / 2 : ℝ) ≤ |(E p).val.1 - 1|) ∨ (E p).val.2 = 1)) := by
  obtain ⟨a, ha, haf⟩ := polygon_disk H
  obtain ⟨b, hb, hbf⟩ := flat_disk
  obtain ⟨f, hf⟩ := HyperbolicPants.BoundaryCycle.exists_match (arclengthCycle H) cycle
  obtain ⟨e, he⟩ := extend_chart a b ha hb haf hbf f
  let E := (piecePolygon H).trans e
  have hs (i : Fin 6) (t : unitInterval) : (E (segment H i t)).val = side i t := by
    let q := (arclengthCycle H).edge i t
    have hq : (piecePolygon H (segment H i t)).val = q.val :=
      (piecePolygon_val H _).trans (arclengthCycle_val H i t).symm
    have hfr : (piecePolygon H (segment H i t)).val ∈ frontier (polygon H) :=
      hq.symm ▸ q.property
    have hsub : (⟨(piecePolygon H (segment H i t)).val, hfr⟩ : frontier (polygon H)) = q :=
      Subtype.ext hq
    change (e (piecePolygon H (segment H i t))).val = side i t
    rw [he _ hfr, hsub]
    exact (congrArg Subtype.val (hf i t)).trans (cycle_edge_val i t)
  refine ⟨E, hs, fun p => ?_⟩
  rw [piece_seam_iff, flat_seams_iff]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨i, t, (hs _ _).symm⟩
  · rintro ⟨i, t, hh⟩
    exact ⟨i, t, E.injective (Subtype.ext ((hs _ _).trans hh))⟩

end Bolza.HyperellipticQuotientG9SeparatorMarkedPiece
