/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.Quotient
public import Bolza.ThetaFamily.DoubleAtlasPieceCoordinates

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.PieceChart

open scoped UpperHalfPlane MatrixGroups
open Set Topology
open HyperbolicPants.Gluing
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.DoubleAtlasBall
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.Quotient
open ThinPartUniformizingAction (nativeSL2)

/-- The reference coordinates of the four hexagons. They are fixed across
charts and allow a common orientation choice for each pants. -/
abbrev PieceFrame := Bool → Bool → (ℍ ≃ᵢ ℍ)

/-- There can be two formula branches on the same hexagon at a self-glued
cuff, one for each of the disjoint collar windows. -/
structure PieceChart (l : Lengths) (t : Triple) (frame : PieceFrame) where
  dom : Set (Dumbbell l t)
  coord : dom → ℍ
  isOpen_dom : IsOpen dom
  isOpenEmbedding_coord : IsOpenEmbedding coord
  pieces : ∀ b c : Bool, ∃ a : Bool → SL(2, ℝ), ∀ (q : Piece (hexagon l b))
    (h : incl l t b (pieceInclusion (hexagon l b) c q) ∈ dom),
    ∃ k : Bool, coord ⟨incl l t b (pieceInclusion (hexagon l b) c q), h⟩ =
      nativeSL2 (a k) (frame b c q.val)

variable {l : Lengths} {t : Triple} {frame : PieceFrame}

def chartTotal (A : PieceChart l t frame) (x : Dumbbell l t) : ℍ := by
  classical
  exact if h : x ∈ A.dom then A.coord ⟨x, h⟩ else UpperHalfPlane.I

theorem chartTotal_on (A : PieceChart l t frame) {x : Dumbbell l t} (hx : x ∈ A.dom) :
    chartTotal A x = A.coord ⟨x, hx⟩ := by
  classical
  simp only [chartTotal, dif_pos hx]

theorem piece_representative (x : Dumbbell l t) :
    ∃ (b c : Bool) (q : Piece (hexagon l b)), incl l t b (pieceInclusion (hexagon l b) c q) = x := by
  obtain ⟨⟨b, p⟩, rfl⟩ := (proj_quotient l t).surjective x
  have h : p ∈ range (left (hexagon l b)) ∪ range (right (hexagon l b)) := by
    rw [range_left_union_right]
    exact mem_univ _
  rcases h with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact ⟨b, false, q, rfl⟩
  · exact ⟨b, true, q, rfl⟩

end Bolza.ThetaFamily.Dumbbell.PieceChart
