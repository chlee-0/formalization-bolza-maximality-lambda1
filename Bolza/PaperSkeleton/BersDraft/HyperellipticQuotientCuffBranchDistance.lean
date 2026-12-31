/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffAxis
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffProjection
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchProjection
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffBranchDistance

open Model Geodesics Hyperelliptic HyperellipticQuotientBasic
open HyperellipticQuotientCuffAxis HyperellipticQuotientCuffProjection
open HyperellipticQuotientBranchChart HyperellipticQuotientBranchProjection
open HyperellipticQuotientBranchContinuation
open Metric
open scoped UpperHalfPlane

variable {X : GenusTwo}

private theorem abs_sub_le_abs_add {s u : ℝ}
    (hsu : (0 ≤ s ∧ 0 ≤ u) ∨ (s ≤ 0 ∧ u ≤ 0)) : |s - u| ≤ |s + u| := by
  have h := abs_sub_le s (0 : ℝ) u
  rw [sub_zero, zero_sub, abs_neg] at h
  rcases hsu with ⟨hs, hu⟩ | ⟨hs, hu⟩
  · rw [abs_of_nonneg (add_nonneg hs hu)]
    simpa only [abs_of_nonneg hs, abs_of_nonneg hu] using h
  · rw [abs_of_nonpos (add_nonpos hs hu)]
    rw [abs_of_nonpos hs, abs_of_nonpos hu] at h
    linarith only [h]

/-- Near a branch point each one-sided part of the cuff projects
isometrically in its arclength parameter. -/
theorem projected_cuff_branch_distance (h : Hyperelliptic X)
    (c : SimpleGeodesic X.val) (o : ℝ) (ho : c.periodicExtension o ∈ fixedPoints h) :
    ∃ δ > 0, ∀ s u : ℝ, |s| < δ → |u| < δ →
      ((0 ≤ s ∧ 0 ≤ u) ∨ (s ≤ 0 ∧ u ≤ 0)) →
      dist (projectedCuff h c o s) (projectedCuff h c o u) = c.length * |s - u| := by
  obtain ⟨G, hG, hproj⟩ := exists_centered_cuff_axis c o
  have hz : X.val.projection (G 0) = c.periodicExtension o := by
    simpa only [mul_zero, add_zero] using hproj 0
  have hfix : h.ι (X.val.projection (G 0)) = X.val.projection (G 0) := by
    rw [hz]
    exact ho
  obtain ⟨B⟩ := exists_branch_chart h (G 0) hfix
  let δ := B.radius / c.length
  have hdist (s u : ℝ) :
      dist (G (c.length * s)) (G (c.length * u)) = c.length * |s - u| := by
    rw [hG.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos c.positive]
  have hball (s : ℝ) (hs : |s| < δ) : G (c.length * s) ∈ ball (G 0) B.radius := by
    have he : dist (G (c.length * s)) (G 0) = c.length * |s| := by
      simpa only [mul_zero, sub_zero] using hdist s 0
    rw [mem_ball, he, mul_comm]
    exact (lt_div_iff₀ c.positive).mp hs
  have hq (s : ℝ) : projectedCuff h c o s = projectCover h (G (c.length * s)) :=
    congrArg (project h) (hproj s).symm
  refine ⟨δ, div_pos B.radius_pos c.positive, fun s u hs hu hsign => ?_⟩
  rw [hq s, hq u, dist_projectCover h B (hball s hs) (hball u hu),
    turn_line_reverse B G hG rfl, ← mul_neg, hdist s u, hdist s (-u), sub_neg_eq_add]
  exact min_eq_left (mul_le_mul_of_nonneg_left (abs_sub_le_abs_add hsign) c.positive.le)

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffBranchDistance
