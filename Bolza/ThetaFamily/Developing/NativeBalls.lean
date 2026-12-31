/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.AtlasMetric.NativeSegment
public import Mathlib.Topology.Connected.PathConnected

@[expose] public section

namespace Bolza.ThetaFamily.Developing.NativeBalls

open scoped UpperHalfPlane unitInterval
open Metric Set
open ThetaFamily.AtlasMetric.NativeSegment

/-- Native segments from the center stay inside the open ball. -/
theorem isPathConnected_ball (z : ℍ) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (ball z r) := by
  refine ⟨z, mem_ball_self hr, fun w hw => ?_⟩
  obtain ⟨p, hp⟩ := exists_segment z w
  refine ⟨p, fun t => ?_⟩
  have he := hp t 0
  change dist (p t) (p 0) = dist z w * |(t : ℝ) - 0| at he
  rw [p.source, sub_zero, abs_of_nonneg t.property.1] at he
  apply Metric.mem_ball.mpr
  rw [he]
  exact (mul_le_of_le_one_right dist_nonneg t.property.2).trans_lt
    (by simpa only [dist_comm z w] using Metric.mem_ball.mp hw)

end Bolza.ThetaFamily.Developing.NativeBalls
