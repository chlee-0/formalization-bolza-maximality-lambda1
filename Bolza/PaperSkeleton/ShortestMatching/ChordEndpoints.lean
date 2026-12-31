/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchProjection
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchContinuation

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ShortestMatching.ChordEndpoints

open Model Metric
open BersDraft.Hyperelliptic
open BersDraft.HyperellipticQuotientBranchChart
open BersDraft.HyperellipticQuotientBranchContinuation (turn_line_reverse)
open BersDraft.HyperellipticQuotientBranchProjection
open scoped UpperHalfPlane

/-- Projection to the branch quotient preserves distance between points
on one ray in its branch chart. -/
theorem dist_projectCover_same_ray {X : GenusTwo} {h : Hyperelliptic X} {z : ℍ}
    (B : BranchChart h z) (F : ℝ → ℍ) (hF : Isometry F) (h0 : F 0 = z)
    {s t : ℝ} (hs : F s ∈ ball z B.radius) (ht : F t ∈ ball z B.radius)
    (hside : 0 ≤ s ∧ 0 ≤ t ∨ s ≤ 0 ∧ t ≤ 0) :
    dist (projectCover h (F s)) (projectCover h (F t)) = dist s t := by
  rw [dist_projectCover h B hs ht, turn_line_reverse B F hF h0 t,
    hF.dist_eq, hF.dist_eq, min_eq_left]
  simp only [Real.dist_eq, sub_neg_eq_add]
  apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
  rw [sq_abs, sq_abs]
  rcases hside with hp | hn
  · nlinarith [mul_nonneg hp.1 hp.2]
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos hn.1 hn.2]

end Bolza.PaperSkeleton.ShortestMatching.ChordEndpoints

#print axioms Bolza.PaperSkeleton.ShortestMatching.ChordEndpoints.dist_projectCover_same_ray
