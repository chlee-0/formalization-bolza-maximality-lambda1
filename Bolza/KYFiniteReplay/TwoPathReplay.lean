/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Replay
import Bolza.KYFiniteReplay.TwoPathAdmissible
import Bolza.KYFiniteReplay.TwoPathIntervals

noncomputable section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.TwoPathReplay

open Basic (Cell Interval Problem)
open Analytic (Tables ScalarEnclosure)
open Replay (Action TrimChecked)
open PaperSkeleton.Theta (Point)
open PaperSkeleton.ThetaCoordinates (coordinates)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)
open TwoPathIntervals (product seamBounds scoreUpper)

/-- Scalar lookups at one lower half-length and the specified lower
bound on its absolute twist. -/
structure Endpoints (data : Tables) (a e : ℚ) where
  lengthCosh : Interval
  lengthSinh : Interval
  quarterCosh : Interval
  quarterSinh : Interval
  twistCosh : Interval
  twistSinh : Interval
  lengthCosh_at : data.scalars.cosh a = some lengthCosh
  lengthSinh_at : data.scalars.sinh a = some lengthSinh
  quarterCosh_at : data.scalars.cosh (a / 2) = some quarterCosh
  quarterSinh_at : data.scalars.sinh (a / 2) = some quarterSinh
  twistCosh_at : data.scalars.cosh (a * (1 / 2 - e)) = some twistCosh
  twistSinh_at : data.scalars.sinh (a * (1 / 2 - e)) = some twistSinh
  lengthCosh_nonneg : 0 ≤ lengthCosh.lo
  lengthSinh_pos : 0 < lengthSinh.lo
  quarterCosh_nonneg : 0 ≤ quarterCosh.lo
  quarterSinh_nonneg : 0 ≤ quarterSinh.lo

/-- Check the cyclic seam from `i` to `i + 1`. The argument `e` is the
absolute twist endpoint at `i`, and `f` is the endpoint at `i + 1`. -/
def CheckedAt (data : Tables) (Q : Cell) (i : Fin 3) (e f : ℚ) : Prop :=
  let a := Q.lengths.lo i / 2
  let b := Q.lengths.lo (i + 1) / 2
  0 < a ∧ 0 < b ∧
    ∃ (I : Endpoints data a e) (J : Endpoints data b f) (M H : Interval),
      data.scalars.cosh (Q.lengths.hi (i + 2) / 2) = some M ∧
      data.scalars.cosh ((a + b) / 2) = some H ∧ 0 ≤ M.lo ∧
      scoreUpper (seamBounds I.lengthCosh J.lengthCosh I.lengthSinh J.lengthSinh M)
        (product I.quarterCosh J.quarterCosh) (product I.quarterSinh J.quarterSinh)
        I.twistCosh.hi J.twistCosh.hi I.twistSinh.hi J.twistSinh.hi < H.lo

set_option maxHeartbeats 1600000 in
theorem excludes_at {problem : Problem} {data : Tables} {Q : Cell} {i : Fin 3} {e f : ℚ}
    (hTest : CheckedAt data Q i e f)
    (scalars : ScalarEnclosure problem data.scalars)
    (p : Point) (hp : Admissible p) (hbox : Q.box.contains (coordinates p))
    (he : (e : ℝ) ≤ |p.ratios i|) (hf : (f : ℝ) ≤ |p.ratios (i + 1)|) : False := by
  let a : ℚ := Q.lengths.lo i / 2
  let b : ℚ := Q.lengths.lo (i + 1) / 2
  obtain ⟨ha, hb, I, J, M, H, hM, hH, hM₀, hscore⟩ := hTest
  let A : ℝ := a
  let B : ℝ := b
  let X : ℝ := M.hi
  let R : ℝ := (X + Real.cosh A * Real.cosh B) / (Real.sinh A * Real.sinh B)
  have hA : 0 < A := Rat.cast_pos.mpr ha
  have hB : 0 < B := Rat.cast_pos.mpr hb
  have hlo (j : Fin 3) : ((Q.lengths.lo j : ℝ) / 2) ≤ p.lengths.val j / 2 := by
    have hl : (Q.lengths.lo j : ℝ) ≤ p.lengths.val j := (hbox (.inl j)).1
    exact div_le_div_of_nonneg_right hl (by norm_num)
  have hAi : A ≤ p.lengths.val i / 2 := by simpa only [A, a, Rat.cast_div, Rat.cast_ofNat] using hlo i
  have hBj : B ≤ p.lengths.val (i + 1) / 2 := by
    simpa only [B, b, Rat.cast_div, Rat.cast_ofNat] using hlo (i + 1)
  have hC {r : ℚ} {W : Interval} (h : data.scalars.cosh r = some W) :
      W.contains (Real.cosh (r : ℝ)) := scalars.2.2.1 r W h
  have hS {r : ℚ} {W : Interval} (h : data.scalars.sinh r = some W) :
      W.contains (Real.sinh (r : ℝ)) := scalars.2.2.2.1 r W h
  have hX : Real.cosh (p.lengths.val (i + 2) / 2) ≤ X := by
    have hhi : p.lengths.val (i + 2) ≤ (Q.lengths.hi (i + 2) : ℝ) := (hbox (.inl (i + 2))).2
    have hc := div_le_div_of_nonneg_right hhi (show (0 : ℝ) ≤ 2 by norm_num)
    have hn : 0 ≤ p.lengths.val (i + 2) / 2 := (half_pos (p.lengths.property (i + 2))).le
    have hCosh : Real.cosh (p.lengths.val (i + 2) / 2) ≤
        Real.cosh ((Q.lengths.hi (i + 2) : ℝ) / 2) := Real.cosh_le_cosh.mpr
      (by simpa only [abs_of_nonneg hn, abs_of_nonneg (hn.trans hc)] using hc)
    exact hCosh.trans (by simpa only [X, Rat.cast_div, Rat.cast_ofNat] using (hC hM).2)
  have hR : 1 ≤ R := (FoldDistance.one_le_seam
    (half_pos (p.lengths.property i)) (half_pos (p.lengths.property (i + 1))) _).trans
      (FoldDistance.seam_le_upper hA hB hAi hBj hX)
  have hXR : M.contains X := ⟨(hC hM).1.trans (hC hM).2, le_rfl⟩
  have hr := TwoPathIntervals.seamBounds_contains I.lengthCosh_nonneg J.lengthCosh_nonneg hM₀
    I.lengthSinh_pos J.lengthSinh_pos (hC I.lengthCosh_at) (hC J.lengthCosh_at)
    (hS I.lengthSinh_at) (hS J.lengthSinh_at) hXR
  have hP := TwoPathIntervals.product_contains I.quarterCosh_nonneg J.quarterCosh_nonneg
    (hC I.quarterCosh_at) (hC J.quarterCosh_at)
  have hs := TwoPathIntervals.product_contains I.quarterSinh_nonneg J.quarterSinh_nonneg
    (hS I.quarterSinh_at) (hS J.quarterSinh_at)
  have hh (j : Fin 3) : |p.ratios j| ≤ 1 / 2 := abs_le.mpr (hp.2.2.2.1 j)
  have hz : 0 ≤ A * (1 / 2 - (e : ℝ)) := mul_nonneg hA.le (sub_nonneg.mpr (he.trans (hh i)))
  have hw : 0 ≤ B * (1 / 2 - (f : ℝ)) := mul_nonneg hB.le (sub_nonneg.mpr (hf.trans (hh (i + 1))))
  have hP' : (product I.quarterCosh J.quarterCosh).contains
      (Real.cosh (A / 2) * Real.cosh (B / 2)) := by
    simpa only [A, B, a, b, Rat.cast_div, Rat.cast_ofNat] using hP
  have hs' : (product I.quarterSinh J.quarterSinh).contains
      (Real.sinh (A / 2) * Real.sinh (B / 2)) := by
    simpa only [A, B, a, b, Rat.cast_div, Rat.cast_ofNat] using hs
  have hcz : Real.cosh (A * (1 / 2 - (e : ℝ))) ≤ (I.twistCosh.hi : ℝ) := by
    simpa only [A, a, Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
      using (hC I.twistCosh_at).2
  have hcw : Real.cosh (B * (1 / 2 - (f : ℝ))) ≤ (J.twistCosh.hi : ℝ) := by
    simpa only [B, b, Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
      using (hC J.twistCosh_at).2
  have hsz : Real.sinh (A * (1 / 2 - (e : ℝ))) ≤ (I.twistSinh.hi : ℝ) := by
    simpa only [A, a, Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
      using (hS I.twistSinh_at).2
  have hsw : Real.sinh (B * (1 / 2 - (f : ℝ))) ≤ (J.twistSinh.hi : ℝ) := by
    simpa only [B, b, Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
      using (hS J.twistSinh_at).2
  have hUpper := TwoPathIntervals.score_le_upper (r := R) (p := A / 2) (q := B / 2)
    (cz := I.twistCosh.hi) (cw := J.twistCosh.hi) (sz := I.twistSinh.hi) (sw := J.twistSinh.hi)
    hR (div_nonneg hB.le zero_le_two) hz hw hr hP' hs'
    (mul_nonneg I.quarterSinh_nonneg J.quarterSinh_nonneg) hcz hcw hsz hsw
  have hReal : (scoreUpper (seamBounds I.lengthCosh J.lengthCosh I.lengthSinh J.lengthSinh M)
      (product I.quarterCosh J.quarterCosh) (product I.quarterSinh J.quarterSinh)
      I.twistCosh.hi J.twistCosh.hi I.twistSinh.hi J.twistSinh.hi : ℝ) < (H.lo : ℝ) := by
    exact_mod_cast hscore
  have hThreshold : (H.lo : ℝ) ≤ Real.cosh ((A + B) / 2) := by
    simpa only [A, B, a, b, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat] using (hC hH).1
  exact TwoPathAdmissible.excludes p hp i hA hB hAi hBj hX he hf
    (hUpper.trans_lt (hReal.trans_le hThreshold))

/-- The checker accepts either ordering of the same cyclic pair. -/
def CheckedPair (data : Tables) (Q : Cell) (i j : Fin 3) (e f : ℚ) : Prop :=
  (j = i + 1 ∧ CheckedAt data Q i e f) ∨ (i = j + 1 ∧ CheckedAt data Q j f e)

theorem excludes_pair {problem : Problem} {data : Tables} {Q : Cell} {i j : Fin 3} {e f : ℚ}
    (h : CheckedPair data Q i j e f) (scalars : ScalarEnclosure problem data.scalars)
    (p : Point) (hp : Admissible p) (hbox : Q.box.contains (coordinates p))
    (he : (e : ℝ) ≤ |p.ratios i|) (hf : (f : ℝ) ≤ |p.ratios j|) : False := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact excludes_at h scalars p hp hbox he hf
  · exact excludes_at h scalars p hp hbox hf he

/-- The minimum absolute twist certified by the signed box. -/
def absLower (I : Interval) : ℚ := max 0 (max I.lo (-I.hi))

private theorem absLower_le {I : Interval} {x : ℝ} (h : I.contains x) :
    (absLower I : ℝ) ≤ |x| := by
  rw [absLower, Rat.cast_max, Rat.cast_max, Rat.cast_zero, Rat.cast_neg]
  exact max_le (abs_nonneg x) (max_le (h.1.trans (le_abs_self x)) ((neg_le_neg h.2).trans (neg_le_abs x)))

theorem checked_exclusion {problem : Problem} {data : Tables} {Q : Cell} {i j : Fin 3}
    (physical : ∀ p, problem.admissible p → Admissible p)
    (hTest : CheckedPair data Q i j (absLower (Q.twists i)) (absLower (Q.twists j))) :
    Action.checked problem data Q (.excludeGeometry (.twoPath i j)) := by
  intro scalars p hp hx
  exact excludes_pair hTest scalars p (physical p hp) hx
    (absLower_le (hx (.inr i))) (absLower_le (hx (.inr j)))

theorem checked_upper {problem : Problem} {data : Tables} {Q : Cell} {i j : Fin 3} {q : ℚ}
    (physical : ∀ p, problem.admissible p → Admissible p)
    (hlo : (Q.twists i).lo ≤ q) (hhi : q ≤ (Q.twists i).hi)
    (hTest : CheckedPair data Q i j q (absLower (Q.twists j))) :
    TrimChecked problem data Q (.upper i q) := by
  refine ⟨hlo, hhi, fun scalars p hp hx hremoved => ?_⟩
  have hr : (q : ℝ) < p.ratios i := hremoved
  exact excludes_pair hTest scalars p (physical p hp) hx (hr.le.trans (le_abs_self _))
    (absLower_le (hx (.inr j)))

theorem checked_lower {problem : Problem} {data : Tables} {Q : Cell} {i j : Fin 3} {q : ℚ}
    (physical : ∀ p, problem.admissible p → Admissible p)
    (hlo : (Q.twists i).lo ≤ q) (hhi : q ≤ (Q.twists i).hi)
    (hTest : CheckedPair data Q i j (-q) (absLower (Q.twists j))) :
    TrimChecked problem data Q (.lower i q) := by
  refine ⟨hlo, hhi, fun scalars p hp hx hremoved => ?_⟩
  have hr : p.ratios i < (q : ℝ) := hremoved
  have he : ((-q : ℚ) : ℝ) ≤ |p.ratios i| := by
    rw [Rat.cast_neg]
    exact (neg_le_neg hr.le).trans (neg_le_abs _)
  exact excludes_pair hTest scalars p (physical p hp) hx he (absLower_le (hx (.inr j)))

end Bolza.KYFiniteReplay.TwoPathReplay

#print axioms Bolza.KYFiniteReplay.TwoPathReplay.excludes_at
#print axioms Bolza.KYFiniteReplay.TwoPathReplay.excludes_pair
#print axioms Bolza.KYFiniteReplay.TwoPathReplay.checked_exclusion
#print axioms Bolza.KYFiniteReplay.TwoPathReplay.checked_upper
#print axioms Bolza.KYFiniteReplay.TwoPathReplay.checked_lower
