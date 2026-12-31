/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.KYFiniteReplay.FoldDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.TwoPath

open Real
open FoldDistance

/-- The two crossing costs in the shortest-matching comparison, according
to whether the selected signed representatives have the same sign. -/
def costs (same : Bool) (C a b v w : ℝ) : ℝ :=
  if same then distance C (a * v) (-(b * (1 - w))) +
      distance C (a * (1 - v)) (-(b * w))
  else distance C (a * v) (-(b * w)) +
      distance C (a * (1 - v)) (-(b * (1 - w)))

private theorem scaled_crossing_le {C R a b A B v w : ℝ}
    (hC : 1 ≤ C) (hCR : C ≤ R) (ha : A ≤ a) (hb : B ≤ b)
    (hv : 0 ≤ v) (hw : 0 ≤ w) :
    distance C (a * v) (-(b * w)) ≤
      distance R (A * v) (-(B * w)) + (a - A) * v + (b - B) * w := by
  refine (distance_le_of_seam_le hC hCR _ _).trans ?_
  have h := distance_le_add_offsets (hC.trans hCR) (A * v) (-(B * w)) (a * v) (-(b * w))
  rw [show a * v - A * v = (a - A) * v by ring,
    show -(b * w) - -(B * w) = -((b - B) * w) by ring, abs_neg,
    abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ha) hv),
    abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hb) hw)] at h
  exact h

/-- In the two crossings each cuff contributes one near and one far
offset. The total increase in the two costs is at most the increase in
the sum of the half-lengths. -/
theorem necessary_at_lower_lengths (same : Bool) {C R a b A B v w : ℝ}
    (hC : 1 ≤ C) (hCR : C ≤ R) (ha : A ≤ a) (hb : B ≤ b)
    (hv : 0 ≤ v) (hv₁ : v ≤ 1) (hw : 0 ≤ w) (hw₁ : w ≤ 1)
    (h : a + b ≤ costs same C a b v w) :
    A + B ≤ costs same R A B v w := by
  have hScale {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :=
    scaled_crossing_le hC hCR ha hb hx hy
  cases same
  · simp only [costs, Bool.false_eq_true, if_false] at h ⊢
    nlinarith only [h, hScale hv hw, hScale (sub_nonneg.mpr hv₁) (sub_nonneg.mpr hw₁)]
  · simp only [costs, if_true] at h ⊢
    nlinarith only [h, hScale hv (sub_nonneg.mpr hw₁), hScale (sub_nonneg.mpr hv₁) hw]

private theorem cosh_midpoint_le {a x y : ℝ} (ha : 0 ≤ a)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : a ≤ x + y) :
    cosh (a / 2) ≤ (cosh x + cosh y) / 2 := by
  have hMid : cosh (a / 2) ≤ cosh ((x + y) / 2) := cosh_le_cosh.mpr (by
    rw [abs_of_nonneg (div_nonneg ha zero_le_two), abs_of_nonneg (div_nonneg (add_nonneg hx hy) zero_le_two)]
    linarith only [h])
  have hSum : cosh x + cosh y =
      2 * cosh ((x + y) / 2) * cosh ((x - y) / 2) := by
    have h₁ := cosh_add ((x + y) / 2) ((x - y) / 2)
    have h₂ := cosh_sub ((x + y) / 2) ((x - y) / 2)
    rw [show (x + y) / 2 + (x - y) / 2 = x by ring] at h₁
    rw [show (x + y) / 2 - (x - y) / 2 = y by ring] at h₂
    linarith only [h₁, h₂]
  have hProd := mul_le_mul_of_nonneg_left (one_le_cosh ((x - y) / 2))
    (cosh_pos ((x + y) / 2)).le
  linarith only [hMid, hSum, hProd]

/-- The majorant for the average of the two crossing coshes at unsigned
deviations `z,w` from the two half-cuff midpoints. -/
def score (R p q z w : ℝ) : ℝ :=
  (R * (cosh p * cosh q) - sinh p * sinh q) * cosh z * cosh w +
    |cosh p * cosh q - R * (sinh p * sinh q)| * sinh z * sinh w

private theorem argument_average_le (same : Bool) (R p q z w : ℝ)
    (hz : 0 ≤ z) (hw : 0 ≤ w) :
    (if same then argument R (p - z) (-(q + w)) + argument R (p + z) (-(q - w))
      else argument R (p - z) (-(q - w)) + argument R (p + z) (-(q + w))) / 2 ≤
      score R p q z w := by
  let P := cosh p * cosh q
  let S := sinh p * sinh q
  have hProd : 0 ≤ sinh z * sinh w :=
    mul_nonneg (sinh_nonneg_iff.mpr hz) (sinh_nonneg_iff.mpr hw)
  have hUpper := mul_le_mul_of_nonneg_right (le_abs_self (P - R * S)) hProd
  have hLower := mul_le_mul_of_nonneg_right (neg_le_abs (P - R * S)) hProd
  cases same
  · simp only [Bool.false_eq_true, if_false]
    have h : (argument R (p - z) (-(q - w)) + argument R (p + z) (-(q + w))) / 2 =
        (R * P - S) * cosh z * cosh w - (P - R * S) * sinh z * sinh w := by
      simp only [P, S, argument, cosh_neg, sinh_neg, cosh_add, cosh_sub, sinh_add, sinh_sub]
      ring
    rw [h]
    change _ ≤ (R * P - S) * cosh z * cosh w + |P - R * S| * sinh z * sinh w
    linarith only [hLower]
  · simp only [if_true]
    have h : (argument R (p - z) (-(q + w)) + argument R (p + z) (-(q - w))) / 2 =
        (R * P - S) * cosh z * cosh w + (P - R * S) * sinh z * sinh w := by
      simp only [P, S, argument, cosh_neg, sinh_neg, cosh_add, cosh_sub, sinh_add, sinh_sub]
      ring
    rw [h]
    change _ ≤ (R * P - S) * cosh z * cosh w + |P - R * S| * sinh z * sinh w
    linarith only [hUpper]

theorem score_mono {R p q z w Z W : ℝ} (hR : 1 ≤ R) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hzZ : z ≤ Z) (hwW : w ≤ W) :
    score R p q z w ≤ score R p q Z W := by
  have hP : 0 ≤ cosh p * cosh q := mul_nonneg (cosh_pos p).le (cosh_pos q).le
  have hSP := mul_le_mul (sinh_lt_cosh p).le (sinh_lt_cosh q).le
    (sinh_nonneg_iff.mpr hq) (cosh_pos p).le
  have hRP := mul_le_mul_of_nonneg_right hR hP
  have hcoeff : 0 ≤ R * (cosh p * cosh q) - sinh p * sinh q :=
    sub_nonneg.mpr (hSP.trans (by simpa only [one_mul] using hRP))
  have hC (x y : ℝ) (hx : 0 ≤ x) (h : x ≤ y) : cosh x ≤ cosh y :=
    cosh_le_cosh.mpr (by simpa only [abs_of_nonneg hx, abs_of_nonneg (hx.trans h)] using h)
  have hcosh := mul_le_mul (hC z Z hz hzZ) (hC w W hw hwW) (cosh_pos w).le (cosh_pos Z).le
  have hsinh := mul_le_mul (sinh_le_sinh.mpr hzZ) (sinh_le_sinh.mpr hwW)
    (sinh_nonneg_iff.mpr hw) (sinh_nonneg_iff.mpr (hz.trans hzZ))
  have h₁ := mul_le_mul_of_nonneg_left hcosh hcoeff
  have h₂ := mul_le_mul_of_nonneg_left hsinh (abs_nonneg (cosh p * cosh q - R * (sinh p * sinh q)))
  unfold score
  simpa only [mul_assoc] using add_le_add h₁ h₂

/-- Real two-path exclusion at lower half-lengths `A,B` and lower bounds
`e,f` on the absolute twist ratios. -/
theorem excludes (same : Bool) {R A B v w e f : ℝ} (hR : 1 ≤ R)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hv : v ≤ 1 / 2) (hw : w ≤ 1 / 2)
    (he : e ≤ v) (hf : f ≤ w) (h : A + B ≤ costs same R A B v w)
    (htest : score R (A / 2) (B / 2) (A * (1 / 2 - e)) (B * (1 / 2 - f)) <
      cosh ((A + B) / 2)) : False := by
  let p := A / 2
  let q := B / 2
  let z := A * (1 / 2 - v)
  let t := B * (1 / 2 - w)
  have hz : 0 ≤ z := mul_nonneg hA (sub_nonneg.mpr hv)
  have ht : 0 ≤ t := mul_nonneg hB (sub_nonneg.mpr hw)
  have hAv : A * v = p - z := by dsimp [p, z]; ring
  have hAv' : A * (1 - v) = p + z := by dsimp [p, z]; ring
  have hBw : B * w = q - t := by dsimp [q, t]; ring
  have hBw' : B * (1 - w) = q + t := by dsimp [q, t]; ring
  have hCosh (x y x' y' : ℝ) (hs : A + B ≤ distance R x y + distance R x' y') :
      cosh ((A + B) / 2) ≤ (argument R x y + argument R x' y') / 2 := by
    have hmid := cosh_midpoint_le (add_nonneg hA hB)
      (distance_nonneg hR x y) (distance_nonneg hR x' y') hs
    simpa only [cosh_distance hR] using hmid
  have hAvg := argument_average_le same R p q z t hz ht
  have hNecessary : cosh ((A + B) / 2) ≤ score R p q z t := by
    rw [costs, hAv, hAv', hBw, hBw'] at h
    cases same
    · simp only [Bool.false_eq_true, if_false] at h hAvg
      exact (hCosh _ _ _ _ h).trans hAvg
    · simp only [if_true] at h hAvg
      exact (hCosh _ _ _ _ h).trans hAvg
  have hzBound : z ≤ A * (1 / 2 - e) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left he _) hA
  have htBound : t ≤ B * (1 / 2 - f) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hf _) hB
  exact (not_lt_of_ge (hNecessary.trans (score_mono hR (div_nonneg hA zero_le_two) (div_nonneg hB zero_le_two)
    hz ht hzBound htBound))) htest

end Bolza.KYFiniteReplay.TwoPath

#print axioms Bolza.KYFiniteReplay.TwoPath.necessary_at_lower_lengths
#print axioms Bolza.KYFiniteReplay.TwoPath.score_mono
#print axioms Bolza.KYFiniteReplay.TwoPath.excludes
