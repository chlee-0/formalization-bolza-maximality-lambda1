/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.Cuffs
public import Bolza.ThetaFamily.Symmetry.PantsCongruence
public import Bolza.PaperSkeleton.MetricPants.ActualSideGluingMotion

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.RealizeHexagon

open scoped UpperHalfPlane
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Uniqueness
open HyperbolicPolygons.Area (region)
open HyperbolicPants.Gluing
open PaperSkeleton.Theta (Lengths)
open PaperSkeleton.MetricPants.ActualSideGluingMotion (mem_region_transport mem_side_transport)
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.Dumbbell.Cuffs
open ThetaFamily.Symmetry.HexagonRelabel
open ThetaFamily.Symmetry.PantsCongruence

/-- Identify the actual hexagon, with its separator placed at cuff zero,
with the fixed model. Keep the side labels and the ambient isometry. -/
theorem model_hexagon (l : Lengths) (b : Bool) (H : RightAngledHexagon)
    (a : Fin 3) (backwards : Bool)
    (hl : ∀ i, H.length (cuffIndex (cuffLabel a backwards i)) =
      l.val (pantsLengthIndex b i) / 2) :
    ∃ m : ℍ ≃ᵢ ℍ,
      (∀ j, m (H.vertex (vertexIndex a backwards j)) = (hexagon l b).vertex j) ∧
      (∀ z, m z ∈ region (hexagon l b) ↔ z ∈ region H) ∧
      (∀ j z, m z ∈ (hexagon l b).side j ↔ z ∈ H.side (sideIndex a backwards j)) := by
  let K := hexagon l b
  let J := relabel H a backwards
  have hlen (i : Fin 3) : J.length (cuffIndex i) = K.length (cuffIndex i) := by
    change (relabel H a backwards).length (cuffIndex i) = K.length (cuffIndex i)
    rw [relabel_length, sideIndex_cuff, hl]
    exact (HyperbolicPants.Lengths.hexagon_length
      (pantsLengths l b).val (pantsLengths l b).property i).symm
  obtain ⟨m, hm⟩ := hexagon_unique J K (hlen 0) (hlen 1) (hlen 2)
  refine ⟨m, ?_, ?_, ?_⟩
  · intro j
    rw [← relabel_vertex]
    exact hm j
  · exact fun z => (mem_region_transport J K m hm z).trans (mem_relabel_region H a backwards z)
  · exact fun j z =>
      (mem_side_transport J K m hm j z).trans (mem_relabel_side H a backwards j z)

/-- The congruence of marked hexagons gives the corresponding congruence
of closed seam-double pants, with either choice of the first sheet. -/
theorem model_pants (l : Lengths) (b : Bool) (H : RightAngledHexagon)
    (a : Fin 3) (backwards flip : Bool)
    (hl : ∀ i, H.length (cuffIndex (cuffLabel a backwards i)) =
      l.val (pantsLengthIndex b i) / 2) :
    ∃ (m : ℍ ≃ᵢ ℍ) (E : Piece H ≃ᵢ Piece (hexagon l b)) (F : Pants H ≃ᵢ Pants (hexagon l b)),
      (∀ p, (E p).val = m p.val) ∧
      (∀ c p, F (pieceInclusion H c p) = pieceInclusion (hexagon l b) (sheet flip c) (E p)) ∧
      (∀ j, m (H.vertex (vertexIndex a backwards j)) = (hexagon l b).vertex j) ∧
      (∀ j z, m z ∈ (hexagon l b).side j ↔ z ∈ H.side (sideIndex a backwards j)) := by
  obtain ⟨m, hvertices, hregion, hfaces⟩ := model_hexagon l b H a backwards hl
  let E := restrictPiece m hregion
  have hseam := map_seamSet E a backwards (fun j p => hfaces j p.val)
  exact ⟨m, E, liftPiece E hseam flip, restrictPiece_val m hregion,
    liftPiece_incl E hseam flip, hvertices, hfaces⟩

end Bolza.ThetaFamily.Dumbbell.RealizeHexagon
