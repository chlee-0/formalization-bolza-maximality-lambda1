/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffArc
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffBranchDistance
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientLocalVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffLength

open Model Geodesics Hyperelliptic HyperellipticQuotientBasic
open HyperellipticQuotientCuffProjection HyperellipticQuotientCuffArc
open HyperellipticQuotientCuffBranchDistance HyperellipticQuotientLocalVariation
open Metric Set
open scoped ENNReal

variable {X : GenusTwo}

private theorem half_dist (s t : unitInterval) :
    |((s : ℝ) - t) / 2| = dist s t / 2 := by
  change |((s : ℝ) - t) / 2| = dist (s : ℝ) (t : ℝ) / 2
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), Real.dist_eq]

private theorem half_dist_lt {s t : unitInterval} {r : ℝ} (hs : s ∈ ball t (2 * r)) :
    |((s : ℝ) - t) / 2| < r := by
  rw [half_dist]
  apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  simpa only [mul_comm r 2] using mem_ball.mp hs

private theorem reparam_cuffArc (h : Hyperelliptic X) (c : SimpleGeodesic X.val)
    (o : ℝ) (s t : unitInterval) :
    cuffArc h c o s =
      projectedCuff h c (o + (t : ℝ) / 2) (((s : ℝ) - t) / 2) := by
  change project h (c.periodicExtension (o + (s : ℝ) / 2)) =
    project h (c.periodicExtension (o + (t : ℝ) / 2 + ((s : ℝ) - t) / 2))
  rw [show o + (t : ℝ) / 2 + ((s : ℝ) - t) / 2 = o + (s : ℝ) / 2 by ring]

private theorem cuffArc_at_branch (h : Hyperelliptic X) (c : SimpleGeodesic X.val)
    (o : ℝ) (t : unitInterval) (ht : t = 0 ∨ t = 1)
    (hfix : c.periodicExtension (o + (t : ℝ) / 2) ∈ fixedPoints h) :
    ∃ r > 0, ∀ s ∈ ball t r, ∀ u ∈ ball t r,
      dist (cuffArc h c o s) (cuffArc h c o u) = (c.length / 2) * dist s u := by
  obtain ⟨δ, hδ, hdist⟩ := projected_cuff_branch_distance h c (o + (t : ℝ) / 2) hfix
  refine ⟨2 * δ, mul_pos (by norm_num) hδ, fun s hs u hu => ?_⟩
  have hsign : (0 ≤ ((s : ℝ) - t) / 2 ∧ 0 ≤ ((u : ℝ) - t) / 2) ∨
      (((s : ℝ) - t) / 2 ≤ 0 ∧ ((u : ℝ) - t) / 2 ≤ 0) := by
    rcases ht with rfl | rfl
    · left
      change 0 ≤ ((s : ℝ) - 0) / 2 ∧ 0 ≤ ((u : ℝ) - 0) / 2
      exact ⟨by linarith only [s.property.1], by linarith only [u.property.1]⟩
    · right
      change ((s : ℝ) - 1) / 2 ≤ 0 ∧ ((u : ℝ) - 1) / 2 ≤ 0
      exact ⟨by linarith only [s.property.2], by linarith only [u.property.2]⟩
  rw [reparam_cuffArc h c o s t, reparam_cuffArc h c o u t,
    hdist _ _ (half_dist_lt hs) (half_dist_lt hu) hsign,
    show ((s : ℝ) - t) / 2 - ((u : ℝ) - t) / 2 = ((s : ℝ) - u) / 2 by ring,
    half_dist s u]
  ring

/-- The projected half-cuff has the same local speed at its branch
endpoints as on its regular interior, in the parameter interval topology. -/
theorem cuffArc_local_speed (h : Hyperelliptic X) (c : SimpleGeodesic X.val)
    (o : ℝ) (ho : c.periodicExtension o ∈ fixedPoints h) (t : unitInterval) :
    ∃ r > 0, ∀ s ∈ ball t r, ∀ u ∈ ball t r,
      dist (cuffArc h c o s) (cuffArc h c o u) = (c.length / 2) * dist s u := by
  by_cases ht : c.periodicExtension (o + (t : ℝ) / 2) ∈ fixedPoints h
  · have ht' := (cuffArc_branch_iff h c o ho t).1 (mem_image_of_mem (project h) ht)
    exact cuffArc_at_branch h c o t ht' ht
  · obtain ⟨δ, hδ, hdist⟩ := projected_cuff_local_distance h c o ((t : ℝ) / 2) ht
    refine ⟨2 * δ, mul_pos (by norm_num) hδ, fun s hs u hu => ?_⟩
    have hnear (v : unitInterval) (hv : v ∈ ball t (2 * δ)) :
        |(v : ℝ) / 2 - (t : ℝ) / 2| < δ := by
      rw [← sub_div]
      exact half_dist_lt hv
    change dist (projectedCuff h c o ((s : ℝ) / 2)) (projectedCuff h c o ((u : ℝ) / 2)) = _
    rw [hdist _ _ (hnear s hs) (hnear u hu), ← sub_div, half_dist s u]
    ring

/-- The full metric variation of the projected arc is half the cuff length. -/
theorem cuffArc_variation (h : Hyperelliptic X) (c : SimpleGeodesic X.val)
    (o : ℝ) (ho : c.periodicExtension o ∈ fixedPoints h) :
    eVariationOn (cuffArc h c o) univ = ENNReal.ofReal (c.length / 2) :=
  variation_eq_of_local_speed _ _ (half_pos c.positive) (cuffArc_local_speed h c o ho)

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffLength
