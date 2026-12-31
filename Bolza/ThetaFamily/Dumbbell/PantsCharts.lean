/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasPieceCoordinates
import Bolza.ThetaFamily.DoubleAtlasOffCuff
import Bolza.ThetaFamily.DoubleAtlasPieceWindow

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.PantsCharts

open scoped UpperHalfPlane MatrixGroups
open Set Metric Topology
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines
open HyperbolicPants.Gluing HyperbolicPants.HexagonFaces
open ThetaFamily.CuffCircle ThetaFamily.DoubleAtlasBall ThetaFamily.DoubleAtlasGeometry
open ThetaFamily.DoubleAtlasInterior ThetaFamily.DoubleAtlasSeam ThetaFamily.DoubleAtlasOffCuff
open ThetaFamily.DoubleAtlasPieceWindow ThetaFamily.DoubleAtlasPieceCoordinates
open ThinPartUniformizingAction (nativeSL2)

/-- A pants chart with coordinate formulas on its two hexagons. -/
structure PantsChart (H : RightAngledHexagon) where
  dom : Set (Pants H)
  coord : dom → ℍ
  isOpen_dom : IsOpen dom
  isOpenEmbedding_coord : IsOpenEmbedding coord
  offCuff : ∀ p ∈ dom, ∀ i, p ∉ range (cuffParam H i)
  pieces : PieceCoordinates H dom coord

private theorem interior_pantsChart (H : RightAngledHexagon) (c : Bool)
    (p : Piece H) (hp : p.val ∈ strictOff H ∅) :
    ∃ A : PantsChart H, pieceInclusion H c p ∈ A.dom := by
  obtain ⟨r, hr, E, hE, hn⟩ := interior_ball_chart H c p hp
  have hseams : p ∉ seamSet H := by
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact not_mem_side_of_strict H (hp (seamIndex j) (notMem_empty _)) hj
  obtain ⟨s, hs, hother⟩ := piece_ball_avoids_other H c p hseams
  let V := ball (pieceInclusion H c p) r ∩ ball (pieceInclusion H c p) s
  let j : V → ball (pieceInclusion H c p) r := fun z => ⟨z.val, z.property.1⟩
  have hV : IsOpen V := isOpen_ball.inter isOpen_ball
  have hj : IsOpenEmbedding j :=
    IsOpenEmbedding.of_comp j isOpen_ball.isOpenEmbedding_subtypeVal hV.isOpenEmbedding_subtypeVal
  let f : V → ℍ := fun z => (E (j z)).val
  have hf : IsOpenEmbedding f := isOpen_ball.isOpenEmbedding_subtypeVal.comp
    (E.toHomeomorph.isOpenEmbedding.comp hj)
  have hpieces : PieceCoordinates H V f := by
    apply single_pieceCoordinates c 1
    · intro q hq
      rw [nativeSL2.map_one]
      exact hE q hq.1
    · intro q hq
      exact hother q hq.2
  refine ⟨⟨V, f, hV, hf, fun p h => hn p h.1, hpieces⟩, ?_⟩
  exact ⟨mem_ball_self hr, mem_ball_self hs⟩

private theorem seam_pantsChart (H : RightAngledHexagon) (i : Fin 3) (p : Piece H)
    (hp : p.val ∈ (H.line (seamIndex i)).carrier) (hs : p.val ∈ strictOff H {seamIndex i}) :
    ∃ A : PantsChart H, left H p ∈ A.dom := by
  obtain ⟨r, hr, E, h₀, h₁, hn⟩ := seam_ball_chart H i p hp hs
  let f : ball (left H p) r → ℍ := fun z => (E z).val
  have hf : IsOpenEmbedding f := isOpen_ball.isOpenEmbedding_subtypeVal.comp
    E.toHomeomorph.isOpenEmbedding
  have hpieces : PieceCoordinates H (ball (left H p) r) f :=
    reflected_pieceCoordinates (H.line (seamIndex i)) h₀ h₁
  exact ⟨⟨_, f, isOpen_ball, hf, hn, hpieces⟩, mem_ball_self hr⟩

theorem off_cuff_pantsChart (H : RightAngledHexagon) (p : Pants H)
    (hp : ∀ i, p ∉ range (cuffParam H i)) :
    ∃ A : PantsChart H, p ∈ A.dom := by
  have hcover : p ∈ range (left H) ∪ range (right H) := by
    rw [range_left_union_right]
    exact mem_univ _
  have hrep : ∃ (c : Bool) (q : Piece H), p = pieceInclusion H c q := by
    rcases hcover with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨false, q, rfl⟩
    · exact ⟨true, q, rfl⟩
  obtain ⟨c, q, rfl⟩ := hrep
  rcases active_classification H c q hp with h | ⟨i, hi, hs⟩
  · exact interior_pantsChart H c q h
  · have he : pieceInclusion H c q = left H q := by
      cases c
      · rfl
      · exact (seam_identified H q
          (mem_iUnion.mpr ⟨i, (mem_side_iff H _ _).mpr ⟨q.property, hi⟩⟩)).symm
    rw [he]
    exact seam_pantsChart H i q hi hs

end Bolza.ThetaFamily.Dumbbell.PantsCharts
