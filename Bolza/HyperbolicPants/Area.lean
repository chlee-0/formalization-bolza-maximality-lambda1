/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.Topology
public import Bolza.HyperbolicPolygons.AreaComplete

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPants.Area
open scoped UpperHalfPlane ENNReal
open Set MeasureTheory HyperbolicPolygons.Hexagon
open Gluing
open Bolza.HyperbolicPants.Topology (region_compact)

instance pantsMeasurableSpace (H : RightAngledHexagon) : MeasurableSpace (Pants H) :=
  borel _

instance pantsBorelSpace (H : RightAngledHexagon) : BorelSpace (Pants H) :=
  ⟨rfl⟩

/-- Native hyperbolic area on the closed hexagon, written on the subtype. -/
def pieceArea (H : RightAngledHexagon) : Measure (Piece H) :=
  Measure.comap Subtype.val (volume : Measure ℍ)

private theorem pieceArea_apply (H : RightAngledHexagon) {A : Set (Piece H)}
    (hA : MeasurableSet A) :
    pieceArea H A = (volume : Measure ℍ) (Subtype.val '' A) :=
  Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ hs =>
      (MeasurableEmbedding.subtype_coe (region_compact H).isClosed.measurableSet).measurableSet_image.mpr hs)
    volume hA

/-- Area on the glued metric space, obtained by pushing forward the area
of each hexagon. The overlap is null for both summands. -/
def pantsArea (H : RightAngledHexagon) : Measure (Pants H) :=
  (pieceArea H).map (left H) + (pieceArea H).map (right H)

theorem seams_null (H : RightAngledHexagon) : (volume : Measure ℍ) (seams H) = 0 :=
  measure_iUnion_null (fun _ => ThinPartFanMeasure.spoke_null _ _)

theorem gluedSeams_null (H : RightAngledHexagon) :
    pantsArea H (left H '' seamSet H) = 0 := by
  have hs : IsClosed (seamSet H) := (seams_compact H).isClosed.preimage continuous_subtypeVal
  have hc : IsCompact (left H '' seamSet H) :=
    hs.isCompact.image (left_isometry H).continuous
  rw [pantsArea, Measure.add_apply,
    Measure.map_apply (left_isometry H).continuous.measurable hc.measurableSet,
    Measure.map_apply (right_isometry H).continuous.measurable hc.measurableSet]
  have hL : left H ⁻¹' (left H '' seamSet H) = seamSet H :=
    preimage_image_eq _ (left_isometry H).injective
  have hR : right H ⁻¹' (left H '' seamSet H) = seamSet H := by
    ext p
    constructor
    · rintro ⟨q, _, he⟩
      obtain ⟨rfl, hq⟩ := (left_eq_right_iff H q p).mp he
      exact hq
    · intro hp
      exact ⟨p, hp, seam_identified H p hp⟩
  rw [hL, hR, pieceArea_apply H hs.measurableSet]
  have hsubset : (Subtype.val : Piece H → ℍ) '' seamSet H ⊆ seams H := by
    rintro z ⟨p, hp, he⟩
    rw [← he]
    exact hp
  have hz : (volume : Measure ℍ) (Subtype.val '' seamSet H) = 0 :=
    measure_mono_null hsubset (seams_null H)
  rw [hz, add_zero]

/-- The total area of the seam double is twice the area of its actual hexagon. -/
theorem pantsArea_eq_two_pi (H : RightAngledHexagon) :
    (pantsArea H univ).toReal = 2 * Real.pi := by
  have htotal : pieceArea H univ =
      (volume : Measure ℍ) (HyperbolicPolygons.Area.region H) := by
    rw [pieceArea_apply H MeasurableSet.univ, image_univ, Subtype.range_val]
  rw [pantsArea, Measure.add_apply,
    Measure.map_apply (left_isometry H).continuous.measurable MeasurableSet.univ,
    Measure.map_apply (right_isometry H).continuous.measurable MeasurableSet.univ,
    preimage_univ, preimage_univ, htotal]
  have hf : (volume : Measure ℍ) (HyperbolicPolygons.Area.region H) ≠ ⊤ :=
    (region_compact H).measure_lt_top.ne
  rw [ENNReal.toReal_add hf hf, HyperbolicPolygons.AreaComplete.hexagon_area_eq_pi]
  ring

end Bolza.HyperbolicPants.Area
