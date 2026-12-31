/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientLineContinuation
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchContinuation

open PaperSkeleton.Model Hyperelliptic HyperellipticQuotientBranchChart
open HyperellipticQuotientBranchAngle HyperellipticQuotientLineContinuation
open Metric
open scoped UpperHalfPlane

variable {X : GenusTwo}

/-- On every unit-speed line through the branch centre the lifted
involution reverses arclength. The two halves join on the same geodesic. -/
theorem turn_line_reverse {h : Hyperelliptic X} {z : ℍ} (B : BranchChart h z)
    (G : ℝ → ℍ) (hG : Isometry G) (h0 : G 0 = z) :
    ∀ t : ℝ, B.turn (G t) = G (-t) := by
  let U : ℝ → ℍ := B.turn ∘ G
  let H : ℝ → ℍ := fun t => G (-t)
  have hU : Isometry U := B.turn.isometry.comp hG
  have hH : Isometry H := isometry_reverse_line hG
  have hU0 : U 0 = z := by
    change B.turn (G 0) = z
    rw [h0, B.center_fixed]
  have hH0 : H 0 = z := by simpa only [H, neg_zero] using h0
  let s := B.radius / 2
  have hs : 0 < s := half_pos B.radius_pos
  have hds : dist (G s) z = s := by
    rw [← h0, hG.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hs]
  have hw : G s ∈ ball z B.radius :=
    Metric.mem_ball.mpr (hds.trans_lt (half_lt_self B.radius_pos))
  have hUdir := radialDirection_on_line U hU hs.ne'
  rw [hU0, if_pos hs] at hUdir
  have hGdir := radialDirection_on_line G hG hs.ne'
  rw [h0, if_pos hs] at hGdir
  have hnegone : (-1 : ℝ) ≠ 0 := by linarith
  have hnegpos : ¬ 0 < (-1 : ℝ) := by linarith
  have hHdir : radialDirection z (H 1) = -radialDirection z (G 1) := by
    have hn := radialDirection_on_line G hG hnegone
    rw [h0, if_neg hnegpos] at hn
    exact hn
  have hdir : radialDirection z (U 1) = radialDirection z (H 1) := by
    calc
      _ = radialDirection z (U s) := hUdir.symm
      _ = -radialDirection z (G s) := radialDirection_turn B hw
      _ = -radialDirection z (G 1) := congrArg Neg.neg hGdir
      _ = radialDirection z (H 1) := hHdir.symm
  have he := line_eq_of_radialDirection hU hH (hU0.trans hH0.symm) (by rwa [hU0])
  exact congrFun he

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchContinuation
