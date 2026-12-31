/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.Basic
import Bolza.G4TorusSidesCompactReturnBracket

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskArmBracket

open Set Topology
open G4TorusSidesCompactReturnBracket (exists_frontier_return)

/-- The component through the bank, bounded by the first outer exits
on its two sides. The two outgoing arms are the intervals between the
bank endpoints and these exits. -/
structure ArmBracket (F : C(ℝ, ℂ)) (a b : ℝ) (B : Set ℂ) where
  low : ℝ
  high : ℝ
  low_lt : low < min a b
  high_gt : max a b < high
  low_frontier : F low ∈ frontier B
  high_frontier : F high ∈ frontier B
  middle : Ioo low high ⊆ F ⁻¹' interior B

theorem exists_arm_bracket (F : C(ℝ, ℂ)) {a b : ℝ} {B : Set ℂ}
    (hB : IsClosed B) (hpre : IsCompact (F ⁻¹' B))
    (hbank : F '' uIcc a b ⊆ interior B) : Nonempty (ArmBracket F a b B) := by
  have hmin : F (min a b) ∈ interior B :=
    hbank ⟨min a b, ⟨le_rfl, (min_le_left a b).trans (le_max_left a b)⟩, rfl⟩
  obtain ⟨l, r, hl, hr, hlB, hrB, hmid⟩ :=
    exists_frontier_return F F.continuous hB hpre hmin
  have hr' : max a b < r := by
    apply lt_of_not_ge
    intro h
    exact hrB.2 (hbank ⟨r, ⟨hr.le, h⟩, rfl⟩)
  exact ⟨⟨l, r, hl, hr', hlB, hrB, fun x hx => hmid x hx⟩⟩

end Bolza.G4AmbientJointDiskArmBracket
