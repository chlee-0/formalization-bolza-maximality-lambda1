/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasCuffCases
public import Bolza.ThetaFamily.OrbitSurface.DoubleVolumeData

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.OrbitSurface.DoublePieces

open scoped UpperHalfPlane
open Set Topology MeasureTheory
open HyperbolicPolygons.Hexagon
open HyperbolicPants.Gluing HyperbolicPants.Area
open ThetaFamily.Double ThetaFamily.DoubleTopology ThetaFamily.CuffCircle
open ThetaFamily.DoubleAtlasBall ThetaFamily.DoubleAtlasCuffCases

variable (H : RightAngledHexagon) (t : Fin 3 → ℝ)

/-- Include one of the four closed hexagons in the actual sewn double. -/
def pieceMap (b : Bool × Bool) : Piece H → Double H t :=
  incl H t b.1 ∘ pieceInclusion H b.2

theorem continuous_pieceMap (b : Bool × Bool) : Continuous (pieceMap H t b) :=
  (incl_continuous H t b.1).comp (pieceInclusion_isometry H b.2).continuous

theorem pieceMaps_cover (q : Double H t) : ∃ b p, pieceMap H t b p = q := by
  obtain ⟨⟨b, x⟩, rfl⟩ := (proj_quotient H t).surjective q
  have hx : x ∈ range (left H) ∪ range (right H) := by
    rw [range_left_union_right]
    exact mem_univ x
  rcases hx with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact ⟨(b, false), p, rfl⟩
  · exact ⟨(b, true), p, rfl⟩

theorem piece_side_null : (volume : Measure ℍ) (⋃ i, H.side i) = 0 :=
  measure_iUnion_null fun i => ThinPartFanMeasure.spoke_null _ _

private theorem seam_of_distinct_pieces {b c : Bool} {p q : Piece H}
    (hbc : b ≠ c) (h : pieceInclusion H b p = pieceInclusion H c q) :
    p ∈ seamSet H := by
  cases b <;> cases c
  · exact (hbc rfl).elim
  · exact ((left_eq_right_iff H p q).mp h).2
  · obtain ⟨hpq, hq⟩ := (left_eq_right_iff H q p).mp h.symm
    exact hpq ▸ hq
  · exact (hbc rfl).elim

private theorem cuff_of_piece (b : Bool) (p : Piece H) (i : Fin 3)
    (s : AddCircle (period H i)) (h : pieceInclusion H b p = cuffParam H i s) :
    p.val ∈ H.side (cuffIndex i) := by
  obtain ⟨c, q, hq, he⟩ := cuffParam_piece H i s
  have hpq : p = q := by
    have hh := h.trans he
    cases b <;> cases c
    · exact (left_isometry H).injective hh
    · exact ((left_eq_right_iff H p q).mp hh).1
    · exact ((left_eq_right_iff H q p).mp hh.symm).1.symm
    · exact (right_isometry H).injective hh
  exact hpq.symm ▸ hq

/-- Different closed pieces can meet only at their actual seam or cuff
sides. The statement records the side of the first representative. -/
theorem pieceMap_overlap {b c : Bool × Bool} (hbc : b ≠ c) {p q : Piece H}
    (h : pieceMap H t b p = pieceMap H t c q) :
    p.val ∈ ⋃ i, H.side i := by
  rcases (incl_eq_iff H t b.1 c.1 _ _).mp h with ⟨hb, hpq⟩ | ⟨_, i, s, hp, _⟩
  · have hc : b.2 ≠ c.2 := fun he => hbc (Prod.ext hb he)
    have hs := seam_of_distinct_pieces H hc hpq
    obtain ⟨j, hj⟩ := mem_iUnion.mp (show p.val ∈ seams H from hs)
    exact mem_iUnion.mpr ⟨seamIndex j, hj⟩
  · exact mem_iUnion.mpr ⟨cuffIndex i, cuff_of_piece H b.2 p i s hp⟩

/-- The area of any measurable subset of a closed hexagon is its actual
native area on the plane. -/
theorem pieceArea_eq_volume {S : Set (Piece H)} (hS : MeasurableSet S) :
    pieceArea H S = (volume : Measure ℍ) (Subtype.val '' S) :=
  Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ hs => (MeasurableEmbedding.subtype_coe
      (HyperbolicPants.Topology.region_compact H).isClosed.measurableSet).measurableSet_image.mpr hs)
    volume hS

end Bolza.ThetaFamily.OrbitSurface.DoublePieces
