/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesCrosscutRim
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Convex

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesDiskChord

open Set Metric TauCeti
open G4TorusSidesCrosscutRim

theorem segment_is_crosscut {x y : ℂ} (hx : x ∈ Rim) (hy : y ∈ Rim) (hne : x ≠ y) :
    (Path.segment x y).IsCrosscut (ball (0 : ℂ) 1) := by
  apply Path.isCrosscut_def.mpr
  rw [frontier_ball (0 : ℂ) one_ne_zero]
  refine ⟨Path.segment_injective_of_ne hne, hx, hy, ?_⟩
  intro t ht
  have hs := (strictConvex_closedBall ℝ (0 : ℂ) 1).openSegment_subset
    (sphere_subset_closedBall hx) (sphere_subset_closedBall hy) hne
  rw [interior_closedBall (0 : ℂ) one_ne_zero] at hs
  exact hs (lineMap_mem_openSegment ℝ x y
    (show (t : ℝ) ∈ Ioo (0 : ℝ) 1 from ht))

end Bolza.G4TorusSidesDiskChord
