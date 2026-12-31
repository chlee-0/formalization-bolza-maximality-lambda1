/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlas
public import Bolza.ThetaFamily.Developing.DevelopedCover
public import Bolza.HyperbolicPants.Lengths
public import Bolza.PaperSkeleton.Theta

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.OrbitSurface.ConcreteAtlas

open Set Topology
open HyperbolicPolygons.Hexagon
open PaperSkeleton.Theta (Lengths)
open ThetaFamily.MobiusAtlas
open ThetaFamily.CuffCircle ThetaFamily.Double
open ThetaFamily.DoubleAtlasPieceChart ThetaFamily.DoubleAtlasPieceCriterion
open ThetaFamily.DoubleAtlasOffCuffPieces ThetaFamily.DoubleAtlasCuffPieces
open ThetaFamily.Developing.DevelopedCover

/-- The right-angled hexagon with the specified half-cuff lengths. -/
def thetaHexagon (l : Lengths) : RightAngledHexagon :=
  HyperbolicPants.Lengths.hexagon l.val l.property

theorem thetaHexagon_orientation (l : Lengths) :
    0 < HyperbolicPolygons.FanCoverage.orientation (thetaHexagon l) :=
  HyperbolicPants.Lengths.hexagon_orientation l.val l.property

theorem pieceCharts_cover (H : RightAngledHexagon) (t : Fin 3 → ℝ) (x : Double H t) :
    ∃ c : PieceChart H t, x ∈ c.dom := by
  obtain ⟨⟨b, p⟩, rfl⟩ := (proj_quotient H t).surjective x
  by_cases h : ∃ j, p ∈ range (cuffParam H j)
  · obtain ⟨j, s, rfl⟩ := h
    cases b
    · exact cuff_pieceChart H t j s
    · have he : incl H t true (cuffParam H j s) = incl H t false (paired H t j s) :=
        (incl_eq_iff H t true false _ _).mpr
          (Or.inr ⟨by simp, j, s, rfl, rfl⟩)
      change ∃ c : PieceChart H t, incl H t true (cuffParam H j s) ∈ c.dom
      rw [he]
      exact cuff_pieceChart H t j (ThetaFamily.Fold.fold (period H j) (t j) s)
  · exact off_cuff_pieceChart H t b p (fun i hi => h ⟨i, hi⟩)

/-- The concrete G3f atlas, retaining the formulas on all contributing pieces. -/
def pieceAtlas (H : RightAngledHexagon) (t : Fin 3 → ℝ) :
    MobiusAtlas.{0, 0} (Double H t) where
  ι := PieceChart H t
  dom := PieceChart.dom
  chart := chartTotal
  isOpen_dom := PieceChart.isOpen_dom
  isOpenEmbedding_chart := by
    intro c
    have he : (fun q : c.dom => chartTotal c q.val) = c.coord :=
      funext fun q => chartTotal_on c q.property
    rw [he]
    exact c.isOpenEmbedding_coord
  cover := pieceCharts_cover H t
  compat := pieceChart_compat

/-- The checked G3h1 construction applied to the concrete piece atlas. -/
def pieceCover (H : RightAngledHexagon) (t : Fin 3 → ℝ) :
    DevelopedCover (Double H t) (pieceAtlas H t) :=
  Classical.choice (exists_developedCover (pieceAtlas H t))

end Bolza.ThetaFamily.OrbitSurface.ConcreteAtlas

#print axioms Bolza.ThetaFamily.OrbitSurface.ConcreteAtlas.thetaHexagon_orientation
