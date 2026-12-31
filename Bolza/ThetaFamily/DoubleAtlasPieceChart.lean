/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasPieceCoordinates
public import Bolza.ThetaFamily.DoubleTopology

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasPieceChart

open scoped UpperHalfPlane MatrixGroups
open Set Topology
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.Double ThetaFamily.DoubleAtlasBall
open ThinPartUniformizingAction (nativeSL2)

/-- Local charts on the actual double that carry their orientation formula
on each of the four contributing hexagon pieces. -/
structure PieceChart (H : RightAngledHexagon) (t : Fin 3 → ℝ) where
  dom : Set (Double H t)
  coord : dom → ℍ
  isOpen_dom : IsOpen dom
  isOpenEmbedding_coord : IsOpenEmbedding coord
  pieces : ∀ b c : Bool, ∃ a : SL(2, ℝ), ∀ (q : Piece H)
    (h : incl H t b (pieceInclusion H c q) ∈ dom),
    coord ⟨incl H t b (pieceInclusion H c q), h⟩ = nativeSL2 a (pieceOrientation c q.val)

variable {H : RightAngledHexagon} {t : Fin 3 → ℝ}

def chartTotal (A : PieceChart H t) (x : Double H t) : ℍ := by
  classical
  exact if h : x ∈ A.dom then A.coord ⟨x, h⟩ else UpperHalfPlane.I

theorem chartTotal_on (A : PieceChart H t) {x : Double H t} (h : x ∈ A.dom) :
    chartTotal A x = A.coord ⟨x, h⟩ := by simp only [chartTotal, dif_pos h]

end Bolza.ThetaFamily.DoubleAtlasPieceChart
