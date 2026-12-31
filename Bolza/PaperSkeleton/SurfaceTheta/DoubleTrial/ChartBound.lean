/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.AtlasMetric.ChainMetric
public import Bolza.ThetaFamily.OrbitSurface.ConcreteAtlas

@[expose] public section
noncomputable section

namespace Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.ChartBound

open scoped NNReal
open Set Metric
open HyperbolicPolygons.Hexagon
open ThetaFamily.Double ThetaFamily.DoubleAtlasPieceChart
open ThetaFamily.OrbitSurface.ConcreteAtlas
open ThetaFamily.AtlasMetric.ChainCharts ThetaFamily.AtlasMetric.ChainMetric
open ThetaFamily.AtlasMetric.ChainDistance

variable {H : RightAngledHexagon} {t : Fin 3 → ℝ}

/-- The trial obeys the Lipschitz estimate in a concrete native chart
on an open neighborhood of the point. -/
def HasChartBound (K : ℝ≥0) (F : Double H t → ℝ) (x : Double H t) : Prop :=
  ∃ (C : PieceChart H t) (V : Set (Double H t)), IsOpen V ∧ x ∈ V ∧ V ⊆ C.dom ∧
    ∀ p ∈ V, ∀ q ∈ V, dist (F p) (F q) ≤ (K : ℝ) * dist (chartTotal C p) (chartTotal C q)

/-- The concrete atlas identifies chain distance with native chart
distance on a smaller neighborhood. -/
theorem chain_bound_of_chart {K : ℝ≥0} {F : Double H t → ℝ} {x : Double H t}
    (h : HasChartBound K F x) :
    ∃ V : Set (Double H t), IsOpen V ∧ x ∈ V ∧
      ∀ p ∈ V, ∀ q ∈ V, dist (F p) (F q) ≤ (K : ℝ) * chainDist (pieceAtlas H t) p q := by
  obtain ⟨C, V, hV, hx, hdom, hbound⟩ := h
  let A := pieceAtlas H t
  have hxC : x ∈ A.dom C := hdom hx
  obtain ⟨R, hR, himg⟩ := exists_chartClosedBall A C hxC
  let W := chartPreimage A C (ball (A.chart C x) (R / 4))
  refine ⟨V ∩ W, hV.inter (isOpen_chartPreimage A C isOpen_ball),
    ⟨hx, hxC, mem_ball_self (by positivity)⟩, ?_⟩
  intro p hp q hq
  rw [chainDist_eq_chart_dist A C _ hR himg hp.2 hq.2]
  exact hbound p hp.1 q hq.1

end Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.ChartBound
