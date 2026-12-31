/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchContinuation
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcDoubleLine

open Model Hyperelliptic HyperellipticQuotientBasic
open HyperellipticQuotientBranchChart HyperellipticQuotientBranchContinuation
open scoped UpperHalfPlane

variable {X : GenusTwo}

/-- The branch chart acts on a developed line by reflection in the
parameter of the fixed point. -/
theorem reflect_projected_line (h : Hyperelliptic X) (G : ℝ → ℍ) (hG : Isometry G)
    (c : ℝ) (hc : X.val.projection (G c) ∈ fixedPoints h) (t : ℝ) :
    h.ι (X.val.projection (G t)) = X.val.projection (G (2 * c - t)) := by
  let L (s : ℝ) := G (c + s)
  have hL : Isometry L := Isometry.of_dist_eq fun s u => by
    change dist (G (c + s)) (G (c + u)) = dist s u
    rw [hG.dist_eq, Real.dist_eq, Real.dist_eq, show c + s - (c + u) = s - u by ring]
  have hL₀ : L 0 = G c := by simp only [L, add_zero]
  obtain ⟨B⟩ := exists_branch_chart h (G c) hc
  have hturn := turn_line_reverse B L hL hL₀ (t - c)
  have he : h.ι (X.val.projection (L (t - c))) = X.val.projection (L (-(t - c))) :=
    (B.projects_turn (L (t - c))).symm.trans (congrArg X.val.projection hturn)
  change h.ι (X.val.projection (G (c + (t - c)))) =
    X.val.projection (G (c + -(t - c))) at he
  rw [show c + (t - c) = t by ring, show c + -(t - c) = 2 * c - t by ring] at he
  exact he

/-- After a developed branch-to-branch arc is reflected through both
endpoint charts, the projected line repeats with twice its length. -/
theorem double_branch_line_period (h : Hyperelliptic X) (G : ℝ → ℍ) (hG : Isometry G)
    (L : ℝ) (h₀ : X.val.projection (G 0) ∈ fixedPoints h)
    (hL : X.val.projection (G L) ∈ fixedPoints h) :
    Function.Periodic (X.val.projection ∘ G) (2 * L) ∧
      ∀ t : ℝ, h.ι (X.val.projection (G t)) = X.val.projection (G (-t)) := by
  have hrev (t : ℝ) : h.ι (X.val.projection (G t)) = X.val.projection (G (-t)) := by
    simpa only [mul_zero, zero_sub] using reflect_projected_line h G hG 0 h₀ t
  refine ⟨fun t => ?_, hrev⟩
  have he := reflect_projected_line h G hG L hL (-t)
  rw [show 2 * L - -t = t + 2 * L by ring, ← hrev t, h.ι_invol] at he
  exact he.symm

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcDoubleLine
