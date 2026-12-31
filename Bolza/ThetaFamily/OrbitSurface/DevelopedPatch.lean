/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Developing.DevelopedCover

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.OrbitSurface.DevelopedPatch

open scoped UpperHalfPlane MatrixGroups
open Filter Set Topology Metric
open ThetaFamily.MobiusAtlas
open ThetaFamily.AtlasMetric.ChainCharts
open ThetaFamily.AtlasMetric.ChainDistance
open ThetaFamily.AtlasMetric.ChainMetric
open ThetaFamily.Developing.DevelopedCover
open ThinPartUniformizingAction (nativeSL2)

universe u v
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
variable {A : MobiusAtlas.{u, v} X}

/-- A developed projection agrees with a chosen chart on an open patch,
where the chart distance and the chain distance agree on all pairs. -/
theorem exists_developed_patch (D : DevelopedCover X A) (z : ℍ) :
    ∃ (i : A.ι) (a : SL(2, ℝ)) (U : Set ℍ), IsOpen U ∧ z ∈ U ∧
      (∀ w ∈ U, D.pr w ∈ A.dom i ∧ A.chart i (D.pr w) = nativeSL2 a w) ∧
      ∀ w ∈ U, ∀ u ∈ U, chainDist A (D.pr w) (D.pr u) = dist w u := by
  obtain ⟨i, hi, a, ha⟩ := D.local_mobius z
  obtain ⟨R, hR, himg⟩ := exists_chartClosedBall A i hi
  let V := chartPreimage A i (ball (A.chart i (D.pr z)) (R / 4))
  have ho : IsOpen V := isOpen_chartPreimage A i isOpen_ball
  have hzV : D.pr z ∈ V := ⟨hi, mem_ball_self (by positivity)⟩
  have hh : ∀ᶠ w in 𝓝 z, D.pr w ∈ V :=
    ((ho.preimage D.covering.continuous).mem_nhds hzV)
  obtain ⟨U, hU, hUo, hzU⟩ := _root_.eventually_nhds_iff.mp (hh.and ha)
  refine ⟨i, a, U, hUo, hzU, fun w hw => ⟨(hU w hw).1.1, (hU w hw).2⟩, ?_⟩
  intro w hw u hu
  rw [chainDist_eq_chart_dist A i _ hR himg (hU w hw).1 (hU u hu).1,
    (hU w hw).2, (hU u hu).2, (nativeSL2 a).dist_eq]

end Bolza.ThetaFamily.OrbitSurface.DevelopedPatch
