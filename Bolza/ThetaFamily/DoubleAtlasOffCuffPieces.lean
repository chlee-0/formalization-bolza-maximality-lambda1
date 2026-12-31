/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasLiftPieceChart
public import Bolza.ThetaFamily.DoubleAtlasOffCuff

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasOffCuffPieces

open scoped UpperHalfPlane MatrixGroups
open Set Metric Topology
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines
open HyperbolicPants.Gluing HyperbolicPants.HexagonFaces
open ThetaFamily.CuffCircle ThetaFamily.Double
open ThetaFamily.DoubleAtlasGeometry ThetaFamily.DoubleAtlasBall
open ThetaFamily.DoubleAtlasPieceWindow ThetaFamily.DoubleAtlasPieceCoordinates
open ThetaFamily.DoubleAtlasPieceChart ThetaFamily.DoubleAtlasLiftPieceChart
open ThetaFamily.DoubleAtlasInterior ThetaFamily.DoubleAtlasSeam ThetaFamily.DoubleAtlasOffCuff
open ThinPartUniformizingAction (nativeSL2)

private theorem interior_pieceChart (H : RightAngledHexagon) (t : Fin 3 → ℝ)
    (b c : Bool) (p : Piece H) (hp : p.val ∈ strictOff H ∅) :
    ∃ A : PieceChart H t, incl H t b (pieceInclusion H c p) ∈ A.dom := by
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
  obtain ⟨A, hA⟩ := lift_pieceChart H t b hV (fun p hp => hn p hp.1) f hf hpieces
  refine ⟨A, ?_⟩
  rw [hA]
  exact ⟨_, ⟨mem_ball_self hr, mem_ball_self hs⟩, rfl⟩

private theorem seam_pieceChart (H : RightAngledHexagon) (t : Fin 3 → ℝ)
    (b : Bool) (i : Fin 3) (p : Piece H)
    (hp : p.val ∈ (H.line (seamIndex i)).carrier) (hs : p.val ∈ strictOff H {seamIndex i}) :
    ∃ A : PieceChart H t, incl H t b (left H p) ∈ A.dom := by
  obtain ⟨r, hr, E, h₀, h₁, hn⟩ := seam_ball_chart H i p hp hs
  let f : ball (left H p) r → ℍ := fun z => (E z).val
  have hf : IsOpenEmbedding f := isOpen_ball.isOpenEmbedding_subtypeVal.comp E.toHomeomorph.isOpenEmbedding
  have hpieces : PieceCoordinates H (ball (left H p) r) f :=
    reflected_pieceCoordinates (H.line (seamIndex i)) h₀ h₁
  obtain ⟨A, hA⟩ := lift_pieceChart H t b isOpen_ball hn f hf hpieces
  refine ⟨A, ?_⟩
  rw [hA]
  exact ⟨_, mem_ball_self hr, rfl⟩

/-- The interior and seam points of each pants have charts that retain
their ambient formulas on both hexagon pieces. -/
theorem off_cuff_pieceChart (H : RightAngledHexagon) (t : Fin 3 → ℝ) (b : Bool)
    (p : Pants H) (hp : ∀ i, p ∉ range (cuffParam H i)) :
    ∃ A : PieceChart H t, incl H t b p ∈ A.dom := by
  have hcover : p ∈ range (left H) ∪ range (right H) := by
    rw [range_left_union_right]
    exact mem_univ _
  have hrep : ∃ (c : Bool) (q : Piece H), p = pieceInclusion H c q := by
    rcases hcover with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨false, q, rfl⟩
    · exact ⟨true, q, rfl⟩
  obtain ⟨c, q, rfl⟩ := hrep
  rcases active_classification H c q hp with h | ⟨i, hi, hs⟩
  · exact interior_pieceChart H t b c q h
  · have hseam : pieceInclusion H c q = left H q := by
      cases c
      · rfl
      · exact (seam_identified H q
          (mem_iUnion.mpr ⟨i, (mem_side_iff H _ _).mpr ⟨q.property, hi⟩⟩)).symm
    rw [hseam]
    exact seam_pieceChart H t b i q hi hs

end Bolza.ThetaFamily.DoubleAtlasOffCuffPieces
