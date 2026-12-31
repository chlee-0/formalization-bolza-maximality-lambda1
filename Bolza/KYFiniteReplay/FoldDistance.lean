/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.FoldDistance

open Real

/-- Hyperbolic cosine of the crossing distance at signed cuff offsets. -/
def argument (C x y : ℝ) : ℝ :=
  C * cosh x * cosh y + sinh x * sinh y

def distance (C x y : ℝ) : ℝ := arcosh (argument C x y)

theorem one_le_argument {C : ℝ} (hC : 1 ≤ C) (x y : ℝ) :
    1 ≤ argument C x y := by
  calc
    1 ≤ cosh (x + y) := one_le_cosh _
    _ = cosh x * cosh y + sinh x * sinh y := cosh_add _ _
    _ ≤ argument C x y := by
      unfold argument
      have h := mul_le_mul_of_nonneg_right hC (mul_nonneg (cosh_pos x).le (cosh_pos y).le)
      nlinarith only [h]

theorem distance_nonneg {C : ℝ} (hC : 1 ≤ C) (x y : ℝ) :
    0 ≤ distance C x y := arcosh_nonneg (one_le_argument hC x y)

theorem cosh_distance {C : ℝ} (hC : 1 ≤ C) (x y : ℝ) :
    cosh (distance C x y) = argument C x y :=
  cosh_arcosh (one_le_argument hC x y)

theorem distance_comm (C x y : ℝ) :
    distance C x y = distance C y x := by
  unfold distance
  congr 1
  unfold argument
  ring

theorem distance_le_of_seam_le {C R : ℝ} (hC : 1 ≤ C) (hCR : C ≤ R) (x y : ℝ) :
    distance C x y ≤ distance R x y := by
  have hR := hC.trans hCR
  apply (cosh_strictMonoOn.le_iff_le (distance_nonneg hC x y) (distance_nonneg hR x y)).mp
  rw [cosh_distance hC, cosh_distance hR]
  unfold argument
  have h := mul_le_mul_of_nonneg_right hCR (mul_nonneg (cosh_pos x).le (cosh_pos y).le)
  nlinarith only [h]

/-- Moving one cuff foot changes the crossing distance by at most the
arclength moved, for arbitrary signed offsets on the two cuffs. -/
theorem distance_add_left_le {C : ℝ} (hC : 1 ≤ C) (x y t : ℝ) :
    distance C (x + t) y ≤ distance C x y + |t| := by
  let f := argument C x y
  let g := C * sinh x * cosh y + cosh x * sinh y
  let d := distance C x y
  have hd : 0 ≤ d := distance_nonneg hC x y
  have hfd : cosh d = f := cosh_distance hC x y
  have hinvariant : f ^ 2 - g ^ 2 = C ^ 2 * cosh y ^ 2 - sinh y ^ 2 := by
    calc
      _ = (C ^ 2 * cosh y ^ 2 - sinh y ^ 2) * (cosh x ^ 2 - sinh x ^ 2) := by
        dsimp [f, g, argument]
        ring
      _ = _ := by rw [cosh_sq_sub_sinh_sq, mul_one]
  have hC2 : 1 ≤ C ^ 2 := by nlinarith [sq_nonneg (C - 1)]
  have hfg : 1 ≤ f ^ 2 - g ^ 2 := by
    rw [hinvariant]
    nlinarith only [mul_le_mul_of_nonneg_right hC2 (sq_nonneg (cosh y)),
      cosh_sq_sub_sinh_sq y]
  have hg : |g| ≤ sinh d := by
    apply (sq_le_sq₀ (abs_nonneg g) (sinh_nonneg_iff.mpr hd)).mp
    rw [sq_abs]
    have hsq := cosh_sq_sub_sinh_sq d
    rw [hfd] at hsq
    linarith only [hfg, hsq]
  have hst : |sinh t| = sinh |t| := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, abs_of_nonneg (sinh_nonneg_iff.mpr ht)]
    · have hs : sinh t ≤ 0 := by simpa only [sinh_zero] using sinh_le_sinh.mpr ht
      rw [abs_of_nonpos ht, abs_of_nonpos hs, sinh_neg]
  have hterm : g * sinh t ≤ sinh d * sinh |t| := by
    calc
      _ ≤ |g * sinh t| := le_abs_self _
      _ = |g| * sinh |t| := by rw [abs_mul, hst]
      _ ≤ _ := mul_le_mul_of_nonneg_right hg (sinh_nonneg_iff.mpr (abs_nonneg t))
  apply (cosh_strictMonoOn.le_iff_le (distance_nonneg hC (x + t) y)
    (add_nonneg hd (abs_nonneg t))).mp
  rw [cosh_distance hC, cosh_add, hfd, cosh_abs t]
  have hadd : argument C (x + t) y = f * cosh t + g * sinh t := by
    dsimp [f, g, argument]
    rw [cosh_add, sinh_add]
    ring
  rw [hadd]
  linarith only [hterm]

theorem distance_le_add_offsets {C : ℝ} (hC : 1 ≤ C) (x y a b : ℝ) :
    distance C a b ≤ distance C x y + |a - x| + |b - y| := by
  have hx := distance_add_left_le hC x y (a - x)
  rw [show x + (a - x) = a by ring] at hx
  have hy := distance_add_left_le hC y a (b - y)
  rw [show y + (b - y) = b by ring, distance_comm C b a, distance_comm C y a] at hy
  exact hy.trans (add_le_add hx (le_refl (|b - y|)))

private theorem coth_antitone {A a : ℝ} (hA : 0 < A) (hAa : A ≤ a) :
    cosh a / sinh a ≤ cosh A / sinh A := by
  apply (div_le_div_iff₀ (sinh_pos_iff.mpr (hA.trans_le hAa)) (sinh_pos_iff.mpr hA)).mpr
  have h := sinh_nonneg_iff.mpr (sub_nonneg.mpr hAa)
  rw [sinh_sub] at h
  linarith

/-- The right-angled hexagon seam expression for two cuffs and the third
half-length. -/
def seam (a b c : ℝ) : ℝ :=
  (cosh c + cosh a * cosh b) / (sinh a * sinh b)

theorem one_le_seam {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    1 ≤ seam a b c := by
  unfold seam
  have hs := mul_pos (sinh_pos_iff.mpr ha) (sinh_pos_iff.mpr hb)
  apply (le_div_iff₀ hs).mpr
  have h := mul_le_mul (sinh_lt_cosh a).le (sinh_lt_cosh b).le
    (sinh_nonneg_iff.mpr hb.le) (cosh_pos a).le
  linarith only [h, cosh_pos c]

/-- The seam upper bound uses lower half-length endpoints for the two
adjacent cuffs and an upper cosh bound for the third cuff. -/
theorem seam_le_upper {A B a b c X : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hAa : A ≤ a) (hBb : B ≤ b) (hX : cosh c ≤ X) :
    seam a b c ≤ (X + cosh A * cosh B) / (sinh A * sinh B) := by
  have hSA := sinh_pos_iff.mpr hA
  have hSB := sinh_pos_iff.mpr hB
  have hsa := sinh_pos_iff.mpr (hA.trans_le hAa)
  have hsb := sinh_pos_iff.mpr (hB.trans_le hBb)
  have hden := mul_le_mul (sinh_le_sinh.mpr hAa) (sinh_le_sinh.mpr hBb) hSB.le hsa.le
  have hthird := (div_le_div_of_nonneg_right hX (mul_nonneg hsa.le hsb.le)).trans
    (div_le_div_of_nonneg_left ((cosh_pos c).le.trans hX) (mul_pos hSA hSB) hden)
  have hcoth := mul_le_mul (coth_antitone hA hAa) (coth_antitone hB hBb)
    (div_nonneg (cosh_pos b).le hsb.le) (div_nonneg (cosh_pos A).le hSA.le)
  rw [div_mul_div_comm, div_mul_div_comm] at hcoth
  simp only [seam, add_div]
  exact add_le_add hthird hcoth

end Bolza.KYFiniteReplay.FoldDistance

#print axioms Bolza.KYFiniteReplay.FoldDistance.cosh_distance
#print axioms Bolza.KYFiniteReplay.FoldDistance.distance_le_of_seam_le
#print axioms Bolza.KYFiniteReplay.FoldDistance.distance_le_add_offsets
#print axioms Bolza.KYFiniteReplay.FoldDistance.one_le_seam
#print axioms Bolza.KYFiniteReplay.FoldDistance.seam_le_upper
