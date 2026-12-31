/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSpliceDirection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientLineContinuation

open HyperellipticQuotientBranchAngle HyperellipticQuotientRadialCoordinates
open HyperellipticQuotientSpliceDirection
open scoped UpperHalfPlane

private theorem opposite_on_line (G : ℝ → ℍ) (hG : Isometry G) {s t : ℝ}
    (hs : s < 0) (ht : 0 < t) :
    radialDirection (G 0) (G t) = -radialDirection (G 0) (G s) := by
  apply radialDirection_eq_neg_of_dist_add
  · exact fun he => hs.ne (hG.injective he)
  · exact fun he => ht.ne' (hG.injective he)
  have hleft : dist (G 0) (G s) = -s := by
    rw [hG.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonpos hs.le]
  have hright : dist (G 0) (G t) = t := by
    rw [hG.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ht.le]
  rw [hleft, hright, hG.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hs.trans ht).le)]
  ring

theorem radialDirection_on_line (G : ℝ → ℍ) (hG : Isometry G) {t : ℝ} (ht : t ≠ 0) :
    radialDirection (G 0) (G t) =
      if 0 < t then radialDirection (G 0) (G 1) else -radialDirection (G 0) (G 1) := by
  by_cases hpos : 0 < t
  · rw [if_pos hpos]
    have hm : (-1 : ℝ) < 0 := by linarith
    exact (opposite_on_line G hG hm hpos).trans (opposite_on_line G hG hm one_pos).symm
  · rw [if_neg hpos]
    have hneg : t < 0 := lt_of_le_of_ne (le_of_not_gt hpos) ht
    have he := opposite_on_line G hG hneg one_pos
    simpa only [neg_neg] using (congrArg Neg.neg he).symm

/-- Centered unit-speed lines with the same positive ray agree as maps. -/
theorem line_eq_of_radialDirection {G H : ℝ → ℍ} (hG : Isometry G) (hH : Isometry H)
    (h0 : G 0 = H 0) (hdir : radialDirection (G 0) (G 1) = radialDirection (G 0) (H 1)) :
    G = H := by
  funext t
  by_cases ht : t = 0
  · subst t
    exact h0
  have hd : dist (G 0) (G t) = dist (G 0) (H t) :=
    (hG.dist_eq 0 t).trans (by rw [h0, hH.dist_eq])
  apply eq_of_dist_and_radialDirection (z := G 0)
    (fun he => ht (hG.injective he)) (fun he => ht (hH.injective (he.trans h0))) hd
  have hh := radialDirection_on_line H hH ht
  rw [← h0] at hh
  rw [radialDirection_on_line G hG ht, hh, hdir]

theorem isometry_reverse_line {H : ℝ → ℍ} (hH : Isometry H) :
    Isometry (fun t : ℝ => H (-t)) := by
  apply Isometry.of_dist_eq
  intro u v
  change dist (H (-u)) (H (-v)) = dist u v
  rw [hH.dist_eq, Real.dist_eq, Real.dist_eq, show -u - -v = -(u - v) by ring, abs_neg]

/-- If two nonzero legs through a common center realize distance when
spliced, the two centered half-plane lines agree up to reversal. -/
theorem line_continuation_of_dist_add {G H : ℝ → ℍ} (hG : Isometry G) (hH : Isometry H)
    (h0 : G 0 = H 0) {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hd : dist (G s) (H t) = dist (G 0) (G s) + dist (G 0) (H t)) :
    G = H ∨ G = (fun u : ℝ => H (-u)) := by
  have hr := radialDirection_eq_neg_of_dist_add (z := G 0) (u := G s) (v := H t)
    (fun he => hs (hG.injective he)) (fun he => ht (hH.injective (he.trans h0))) hd
  have hh := radialDirection_on_line H hH ht
  rw [← h0] at hh
  rw [radialDirection_on_line G hG hs, hh] at hr
  have hdirs : radialDirection (G 0) (G 1) = radialDirection (G 0) (H 1) ∨
      radialDirection (G 0) (G 1) = -radialDirection (G 0) (H 1) := by
    by_cases hs' : 0 < s
    · by_cases ht' : 0 < t
      · rw [if_pos hs', if_pos ht'] at hr
        exact Or.inr (by simpa only [neg_neg] using congrArg Neg.neg hr.symm)
      · rw [if_pos hs', if_neg ht'] at hr
        exact Or.inl (neg_injective hr.symm)
    · by_cases ht' : 0 < t
      · rw [if_neg hs', if_pos ht', neg_neg] at hr
        exact Or.inl hr.symm
      · rw [if_neg hs', if_neg ht', neg_neg] at hr
        exact Or.inr hr.symm
  rcases hdirs with he | he
  · exact Or.inl (line_eq_of_radialDirection hG hH h0 he)
  · right
    have h0' : G 0 = H (-(0 : ℝ)) := by simpa only [neg_zero] using h0
    have hnegone : (-1 : ℝ) ≠ 0 := by linarith
    have hnegpos : ¬ 0 < (-1 : ℝ) := by linarith
    have hn := radialDirection_on_line H hH hnegone
    rw [← h0, if_neg hnegpos] at hn
    exact line_eq_of_radialDirection hG (isometry_reverse_line hH) h0' (he.trans hn.symm)

/-- A genuine corner gives a strict shortcut in the half-plane. -/
theorem dist_lt_of_distinct_lines {G H : ℝ → ℍ} (hG : Isometry G) (hH : Isometry H)
    (h0 : G 0 = H 0) {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hne : G ≠ H) (hne_rev : G ≠ fun u : ℝ => H (-u)) :
    dist (G s) (H t) < dist (G 0) (G s) + dist (G 0) (H t) := by
  have hle := dist_triangle (G s) (G 0) (H t)
  rw [dist_comm (G s) (G 0)] at hle
  apply lt_of_le_of_ne hle
  intro he
  exact (line_continuation_of_dist_add hG hH h0 hs ht he).elim hne hne_rev

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientLineContinuation
