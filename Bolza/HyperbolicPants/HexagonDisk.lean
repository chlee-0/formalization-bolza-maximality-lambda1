/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.Topology
import Bolza.HyperbolicPolygons.FanCoordinates
import Bolza.HyperbolicPants.HexagonFaces
import Bolza.ThinPartCellRadial

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPants.HexagonDisk
open scoped UpperHalfPlane
open Set Metric
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Area HyperbolicPolygons.FanCoordinates
open HyperbolicPants.Gluing ThinPartNativeHalfspaces
open ThinPartFermi (Plane)
open ThinPartFanTriangles (spoke_mem_iff)
open ThinPartCellRadial (coordinates_openMap)

def polygon (H : RightAngledHexagon) : Set Plane :=
  coordinates '' region H

private theorem polygon_compact (H : RightAngledHexagon) : IsCompact (polygon H) :=
  (HyperbolicPants.Topology.region_compact H).image coordinates_continuous

private theorem polygon_convex (H : RightAngledHexagon) : Convex ℝ (polygon H) := by
  apply convex_iff_segment_subset.mpr
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  rw [← ThinPartFanTriangles.coordinates_spoke]
  exact image_mono (spoke_subset_region H hp hq)

private theorem score_continuous (L : HyperbolicPolygons.Lines.GeodesicLine) :
    Continuous (affineScore L) :=
  ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).sub
    continuous_const

private def strictRegion (H : RightAngledHexagon) : Set ℍ :=
  ⋂ i, {z | affineScore (H.line i) (coordinates z) < 0}

private theorem strictRegion_open (H : RightAngledHexagon) : IsOpen (strictRegion H) :=
  isOpen_iInter_of_finite fun i =>
    isOpen_lt ((score_continuous (H.line i)).comp coordinates_continuous) continuous_const

private theorem strictRegion_subset (H : RightAngledHexagon) : strictRegion H ⊆ region H := by
  intro z hz
  apply mem_iInter.mpr
  intro i
  have hi : affineScore (H.line i) (coordinates z) < 0 := mem_iInter.mp hz i
  rw [score_eq] at hi
  exact (neg_of_mul_neg_left hi (by positivity : 0 ≤ 2 * z.im)).le

private theorem midpoint_strict (H : RightAngledHexagon) :
    (strictRegion H).Nonempty := by
  let z := interpolate (H.vertex 0) (H.vertex 3) (1 / 2) (by norm_num) (by norm_num)
  have he : coordinates z =
      ((1 : ℝ) - 1 / 2) • coordinates (H.vertex 0) + (1 / 2 : ℝ) • coordinates (H.vertex 3) :=
    coordinates_interpolate _ _ _ _ _
  refine ⟨z, mem_iInter.mpr fun i => ?_⟩
  change affineScore (H.line i) (coordinates z) < 0
  rw [he, score_affine_two]
  have h₀ := vertex_score_nonpos H i 0
  have h₃ := vertex_score_nonpos H i 3
  have hneg : affineScore (H.line i) (coordinates (H.vertex 0)) < 0 ∨
      affineScore (H.line i) (coordinates (H.vertex 3)) < 0 := by
    fin_cases i
    · exact Or.inr (vertex_score_neg H 0 3 (by decide +kernel) (by decide +kernel))
    · exact Or.inl (vertex_score_neg H 1 0 (by decide +kernel) (by decide +kernel))
    · exact Or.inl (vertex_score_neg H 2 0 (by decide +kernel) (by decide +kernel))
    · exact Or.inl (vertex_score_neg H 3 0 (by decide +kernel) (by decide +kernel))
    · exact Or.inl (vertex_score_neg H 4 0 (by decide +kernel) (by decide +kernel))
    · exact Or.inr (vertex_score_neg H 5 3 (by decide +kernel) (by decide +kernel))
  rcases hneg with h | h <;> linarith only [h₀, h₃, h]

private theorem polygon_interior_nonempty (H : RightAngledHexagon) :
    (interior (polygon H)).Nonempty := by
  obtain ⟨z, hz⟩ := midpoint_strict H
  exact ⟨coordinates z, interior_maximal (image_mono (strictRegion_subset H))
    (coordinates_openMap _ (strictRegion_open H)) ⟨z, hz, rfl⟩⟩

private theorem polygon_score_nonpos (H : RightAngledHexagon) (i : Fin 6)
    {p : Plane} (hp : p ∈ polygon H) : affineScore (H.line i) p ≤ 0 := by
  obtain ⟨z, hz, rfl⟩ := hp
  exact region_score_nonpos H hz i

private theorem score_zero_not_interior (H : RightAngledHexagon) (i : Fin 6)
    {p : Plane} (hp : affineScore (H.line i) p = 0) : p ∉ interior (polygon H) := by
  intro hpi
  obtain ⟨z, hz⟩ := midpoint_strict H
  let q := coordinates z
  have hq : affineScore (H.line i) q < 0 := mem_iInter.mp hz i
  let ray : ℝ → Plane := fun t => (1 - -t) • p + (-t) • q
  have hray : Continuous ray :=
    ((continuous_const.sub continuous_id.neg).smul continuous_const).add
      (continuous_id.neg.smul continuous_const)
  have hzero : ray 0 ∈ interior (polygon H) := by simpa [ray] using hpi
  have he : Filter.Eventually (fun t : ℝ => ray t ∈ interior (polygon H)) (nhds 0) :=
    (isOpen_interior.preimage hray).mem_nhds hzero
  obtain ⟨t, ht, htr⟩ : ∃ t : ℝ, 0 < t ∧ ray t ∈ interior (polygon H) :=
    Filter.Eventually.exists_gt he
  have hscore := polygon_score_nonpos H i (interior_subset htr)
  change affineScore (H.line i) ((1 - -t) • p + (-t) • q) ≤ 0 at hscore
  rw [score_affine_two, hp, mul_zero, zero_add] at hscore
  exact (not_lt_of_ge hscore) (mul_pos_of_neg_of_neg (neg_neg_of_pos ht) hq)

/-- The polygonal frontier consists exactly of the six labelled sides. -/
theorem polygon_frontier (H : RightAngledHexagon) :
    frontier (polygon H) = ⋃ i, coordinates '' H.side i := by
  rw [← closure_sdiff_interior, (polygon_compact H).isClosed.closure_eq]
  ext p
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hnot⟩
    have hns : z ∉ strictRegion H := fun hs =>
      hnot (interior_maximal (image_mono (strictRegion_subset H))
        (coordinates_openMap _ (strictRegion_open H)) ⟨z, hs, rfl⟩)
    simp only [strictRegion, mem_iInter, mem_setOf_eq] at hns
    push Not at hns
    obtain ⟨i, hi⟩ := hns
    have he := le_antisymm (region_score_nonpos H hz i) hi
    rw [score_eq] at he
    have hline : z ∈ (H.line i).carrier :=
      (mul_eq_zero.mp he).resolve_right (by positivity : 2 * z.im ≠ 0)
    exact mem_iUnion.mpr ⟨i, z, (HyperbolicPants.HexagonFaces.mem_side_iff H i z).mpr
      ⟨hz, hline⟩, rfl⟩
  · intro hp
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hp
    exact ⟨⟨z, side_subset_region H i hz, rfl⟩,
      score_zero_not_interior H i (score_on_side H i hz)⟩

/-- The native piece is homeomorphic to its convex coordinate polygon. -/
def piecePolygon (H : RightAngledHexagon) : Piece H ≃ₜ polygon H := by
  let f : Piece H → polygon H := fun p => ⟨coordinates p.val, ⟨p.val, p.property, rfl⟩⟩
  have hf : Continuous f := (coordinates_continuous.comp continuous_subtypeVal).subtype_mk _
  have hb : Function.Bijective f := by
    constructor
    · intro p q h
      have he := congrArg (fun w : polygon H => w.val) h
      exact Subtype.ext (coordinates_injective he)
    · rintro ⟨x, z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  exact (Equiv.ofBijective f hb).toHomeomorphOfContinuousClosed hf hf.isClosedMap

/-- The coordinate polygon has a disk chart carrying its frontier to the unit sphere. -/
theorem polygon_disk (H : RightAngledHexagon) :
    ∃ e : Plane ≃ₜ Plane, e '' polygon H = closedBall 0 1 ∧
      e '' frontier (polygon H) = sphere 0 1 := by
  obtain ⟨e, _, hc, hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (polygon_convex H) (polygon_interior_nonempty H) (polygon_compact H).isBounded
  rw [(polygon_compact H).isClosed.closure_eq] at hc
  exact ⟨e, hc, hf⟩

end Bolza.HyperbolicPants.HexagonDisk
