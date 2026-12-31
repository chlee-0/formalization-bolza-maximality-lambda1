/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionProjectionNull
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPlacedPieces
import Bolza.PaperSkeleton.IntegratedChart.LengthTileDomain
import Bolza.ThetaFamily.OrbitSurface.ClosedDouble

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionOpenTiles

open Set Model Theta MeasureTheory
open HyperbolicPolygons.Area (region)
open HyperbolicPants.Gluing (Piece Pants)
open ThetaFamily.Double (incl)
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.DoubleDecomposition.PantsInterior (pantsCuffs)
open ThetaFamily.DoubleDecomposition.SewnSides (incl_mem_sewnSide)
open ThetaFamily.DoubleTopology (incl_closedEmbedding)
open ThetaFamily.OrbitSurface.ClosedDouble
  (closedDoubleSurface closedDoubleHomeomorph closedDoubleHomeomorph_projection)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon pieceCover)
open ThetaFamily.OrbitSurface.DoublePieces (pieceMap pieceMaps_cover)
open ThetaFamily.OrbitSurface.ReflectionVolume (pieceMotion_measurePreserving)
open LengthTileDomain (motion)
open AC0070ThetaDistortionPlacedPieces (openHexagon openHexagon_diff_null)
open AC0070ThetaDistortionProjectionNull (projection_image_null)
open scoped UpperHalfPlane MatrixGroups

/-- Away from the projected null tile edges, a sewn point has a
representative in one of the four open placed hexagons. -/
theorem ae_open_tile (l : Lengths) (t : Triple) (a : Bool × Bool → SL(2, ℝ))
    (ha : ∀ j (p : Piece (thetaHexagon l)),
      (pieceCover (thetaHexagon l) t).pr (motion a j p.val) = pieceMap (thetaHexagon l) t j p) :
    ∀ᵐ x ∂PaperSkeleton.Model.volume (closedDoubleSurface l t),
      ∃ (j : Bool × Bool) (p : Piece (thetaHexagon l)), p.val ∈ openHexagon (thetaHexagon l) ∧
        (closedDoubleSurface l t).projection (motion a j p.val) = x := by
  let K := thetaHexagon l
  let X := closedDoubleSurface l t
  let E := region K \ openHexagon K
  let N := ⋃ j, motion a j '' E
  have hEdge (j : Bool × Bool) : (volume : Measure ℍ) (motion a j '' E) = 0 := by
    have h := (pieceMotion_measurePreserving j.2 (a j)).measure_preimage_emb
      (motion a j).toHomeomorph.measurableEmbedding (motion a j '' E)
    change (volume : Measure ℍ) (motion a j ⁻¹' (motion a j '' E)) =
      (volume : Measure ℍ) (motion a j '' E) at h
    rw [preimage_image_eq _ (motion a j).injective, openHexagon_diff_null K] at h
    exact h.symm
  have hNull : PaperSkeleton.Model.volume X (X.projection '' N) = 0 :=
    projection_image_null X (measure_iUnion_null hEdge)
  have hGood : ∀ᵐ x ∂PaperSkeleton.Model.volume X, x ∉ X.projection '' N := by
    rw [ae_iff]
    have he : {x | ¬ x ∉ X.projection '' N} = X.projection '' N := Set.ext fun _ => not_not
    rw [he]
    exact hNull
  filter_upwards [hGood] with x hx
  obtain ⟨j, p, hp⟩ := pieceMaps_cover K t (closedDoubleHomeomorph l t x)
  have he : X.projection (motion a j p.val) = x := by
    apply (closedDoubleHomeomorph l t).injective
    rw [closedDoubleHomeomorph_projection, ha, hp]
  refine ⟨j, p, ?_, he⟩
  by_contra hn
  exact hx ⟨motion a j p.val, mem_iUnion.mpr ⟨j, p.val, ⟨p.property, hn⟩, rfl⟩, he⟩

/-- An open tile readout of a point off the cuffs is on the specified
pants sheet, and its pant coordinate is the specified point. -/
theorem open_tile_reads_bank (l : Lengths) (t : Triple) (a : Bool × Bool → SL(2, ℝ))
    (ha : ∀ j (p : Piece (thetaHexagon l)),
      (pieceCover (thetaHexagon l) t).pr (motion a j p.val) = pieceMap (thetaHexagon l) t j p)
    (j : Bool × Bool) (p : Piece (thetaHexagon l)) (k : Bool) (y : Pants (thetaHexagon l))
    (hy : y ∈ (pantsCuffs (thetaHexagon l))ᶜ)
    (h : closedDoubleHomeomorph l t ((closedDoubleSurface l t).projection (motion a j p.val)) =
      incl (thetaHexagon l) t k y) :
    j.1 = k ∧ pieceInclusion (thetaHexagon l) j.2 p = y := by
  rw [closedDoubleHomeomorph_projection, ha] at h
  change incl (thetaHexagon l) t j.1 (pieceInclusion (thetaHexagon l) j.2 p) =
    incl (thetaHexagon l) t k y at h
  have he : j.1 = k := ((incl_mem_sewnSide _ _ _ _ _).mp ⟨y, hy, h.symm⟩).1
  exact ⟨he, (incl_closedEmbedding _ _ k).injective (by rwa [he] at h)⟩

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionOpenTiles

#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionOpenTiles.ae_open_tile

#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionOpenTiles.open_tile_reads_bank
