/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleDecomposition.SewnSides
public import Bolza.ThetaFamily.OrbitSurface.DoubleArea

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleDecomposition.SideArea

open scoped UpperHalfPlane
open Set Topology MeasureTheory
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Coordinates
open HyperbolicPants.Gluing HyperbolicPants.HexagonFaces HyperbolicPants.Area
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.Double ThetaFamily.DoubleTopology
open ThetaFamily.DoubleAtlasBall
open ThetaFamily.DoubleDecomposition.PantsInterior
open ThetaFamily.DoubleDecomposition.SewnSides
open ThetaFamily.OrbitSurface.ClosedDouble
open ThetaFamily.OrbitSurface.ConcreteAtlas
open ThetaFamily.OrbitSurface.DoublePieces
open ThetaFamily.OrbitSurface.DoubleArea
open ThetaFamily.OrbitSurface.DoubleNativeVolume
open ThetaFamily.OrbitSurface.DoubleVolumeData

variable (H : RightAngledHexagon) (t : Fin 3 → ℝ)

private theorem piece_preimage_cuffs_null (b : Bool) :
    pieceArea H (pieceInclusion H b ⁻¹' pantsCuffs H) = 0 := by
  rw [pieceArea_eq_volume H ((pantsCuffs_closed H).measurableSet.preimage
    (pieceInclusion_isometry H b).continuous.measurable)]
  apply measure_mono_null (t := ⋃ i, H.side i) _ (piece_side_null H)
  rintro _ ⟨p, hp, rfl⟩
  by_contra h
  have hstrict : p ∈ strictCuffs H := by
    intro i
    refine lt_of_le_of_ne (mem_iInter.mp p.property _) ?_
    intro hz
    exact h (mem_iUnion.mpr ⟨cuffIndex i, (mem_side_iff H _ _).mpr ⟨p.property, hz⟩⟩)
  exact ((piece_mem_pantsOpen H b p).mpr hstrict) hp

theorem pantsCuffs_null : pantsArea H (pantsCuffs H) = 0 := by
  have hs := (pantsCuffs_closed H).measurableSet
  rw [pantsArea, Measure.add_apply,
    Measure.map_apply (left_isometry H).continuous.measurable hs,
    Measure.map_apply (right_isometry H).continuous.measurable hs]
  exact (congrArg₂ (· + ·) (piece_preimage_cuffs_null H false)
    (piece_preimage_cuffs_null H true)).trans (zero_add 0)

theorem pantsOpen_full_measure :
    pantsArea H (pantsCuffs H)ᶜ = pantsArea H univ := by
  have h := measure_union (μ := pantsArea H)
    (disjoint_compl_left : Disjoint (pantsCuffs H)ᶜ (pantsCuffs H))
    (pantsCuffs_closed H).measurableSet
  rw [compl_union_self, pantsCuffs_null, add_zero] at h
  exact h.symm

theorem sewnSide_measure (b : Bool) :
    sewnVolume H t (sewnSide H t b) = pantsArea H univ := by
  have hm := (sewnSide_open H t b).measurableSet
  have hpre (c : Bool) : incl H t c ⁻¹' sewnSide H t b =
      if c = b then (pantsCuffs H)ᶜ else ∅ := by
    ext p
    change incl H t c p ∈ sewnSide H t b ↔ _
    rw [incl_mem_sewnSide]
    by_cases he : c = b <;> simp [he]
  rw [sewnVolume, Measure.add_apply, Measure.map_apply (incl_continuous H t false).measurable hm,
    Measure.map_apply (incl_continuous H t true).measurable hm, hpre false, hpre true]
  cases b <;> simp [pantsOpen_full_measure]

/-- The open half of the actual surface has its native pants area. -/
theorem closedDouble_open_side_half_area (l : Lengths) (t : Triple) (b : Bool) :
    (PaperSkeleton.Model.volume (closedDoubleSurface l t)).real
      (closedDoubleHomeomorph l t ⁻¹' sewnSide (thetaHexagon l) t b) = 2 * Real.pi := by
  have hmap : closedDoubleNativeVolume l t (sewnSide (thetaHexagon l) t b) =
      PaperSkeleton.Model.volume (closedDoubleSurface l t)
        (closedDoubleHomeomorph l t ⁻¹' sewnSide (thetaHexagon l) t b) :=
    Measure.map_apply (closedDoubleHomeomorph l t).continuous.measurable
      (sewnSide_open (thetaHexagon l) t b).measurableSet
  change (PaperSkeleton.Model.volume (closedDoubleSurface l t) _).toReal = _
  rw [← hmap, closedDouble_volume_transport, sewnSide_measure, pantsArea_eq_two_pi]

end Bolza.ThetaFamily.DoubleDecomposition.SideArea
