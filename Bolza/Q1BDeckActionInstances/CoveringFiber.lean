/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace Bolza.Q1BDeckActionInstances.CoveringFiber

open Metric Set

/-- A closed ball meets a covering fiber in finitely many points. -/
theorem finite_in_closedBall {X Y : Type*} [MetricSpace X] [ProperSpace X]
    [TopologicalSpace Y] [T1Space Y] {p : X → Y} (hp : IsCoveringMap p)
    (z : X) (y : Y) (r : ℝ) :
    (closedBall z r ∩ p ⁻¹' {y}).Finite := by
  have hdiscrete : IsDiscrete (p ⁻¹' {y}) := ⟨(hp y).discreteTopology_fiber⟩
  have hclosed : IsClosed (p ⁻¹' {y}) := isClosed_singleton.preimage hp.continuous
  exact Metric.finite_isBounded_inter_isClosed hdiscrete isBounded_closedBall hclosed

end Bolza.Q1BDeckActionInstances.CoveringFiber
