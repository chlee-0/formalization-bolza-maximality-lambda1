/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.KYFiniteReplay.Basic
public import Bolza.KYFiniteReplay.TwoPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.TwoPathIntervals

open Basic (Interval)
open Real (cosh sinh)

def product (I J : Interval) : Interval := ⟨I.lo * J.lo, I.hi * J.hi⟩

theorem product_contains {I J : Interval} {x y : ℝ}
    (hI : 0 ≤ I.lo) (hJ : 0 ≤ J.lo) (hx : I.contains x) (hy : J.contains y) :
    (product I J).contains (x * y) := by
  have hi : 0 ≤ (I.lo : ℝ) := by exact_mod_cast hI
  have hj : 0 ≤ (J.lo : ℝ) := by exact_mod_cast hJ
  change ((I.lo * J.lo : ℚ) : ℝ) ≤ x * y ∧ x * y ≤ ((I.hi * J.hi : ℚ) : ℝ)
  rw [Rat.cast_mul, Rat.cast_mul]
  exact ⟨mul_le_mul hx.1 hy.1 hj (hi.trans hx.1),
    mul_le_mul hx.2 hy.2 (hj.trans hy.1) ((hi.trans hx.1).trans hx.2)⟩

/-- Bounds for the seam formula with the third cosh supplied by `M`.
The two adjacent cuffs use the lower half-length endpoints. -/
def seamBounds (CA CB SA SB M : Interval) : Interval :=
  ⟨(CA.lo * CB.lo + M.lo) / (SA.hi * SB.hi),
   (CA.hi * CB.hi + M.hi) / (SA.lo * SB.lo)⟩

theorem seamBounds_contains {CA CB SA SB M : Interval} {A B X : ℝ}
    (hCA₀ : 0 ≤ CA.lo) (hCB₀ : 0 ≤ CB.lo) (hM₀ : 0 ≤ M.lo)
    (hSA₀ : 0 < SA.lo) (hSB₀ : 0 < SB.lo)
    (hCA : CA.contains (cosh A)) (hCB : CB.contains (cosh B))
    (hSA : SA.contains (sinh A)) (hSB : SB.contains (sinh B)) (hM : M.contains X) :
    (seamBounds CA CB SA SB M).contains
      ((X + cosh A * cosh B) / (sinh A * sinh B)) := by
  have hc := product_contains hCA₀ hCB₀ hCA hCB
  have hs := product_contains hSA₀.le hSB₀.le hSA hSB
  have hP : 0 < ((SA.lo * SB.lo : ℚ) : ℝ) := by exact_mod_cast mul_pos hSA₀ hSB₀
  have hN : 0 ≤ ((CA.lo * CB.lo + M.lo : ℚ) : ℝ) := by
    exact_mod_cast add_nonneg (mul_nonneg hCA₀ hCB₀) hM₀
  have hNlo : ((CA.lo * CB.lo + M.lo : ℚ) : ℝ) ≤ X + cosh A * cosh B := by
    rw [Rat.cast_add, add_comm X]
    exact add_le_add hc.1 hM.1
  have hNhi : X + cosh A * cosh B ≤ ((CA.hi * CB.hi + M.hi : ℚ) : ℝ) := by
    rw [Rat.cast_add, add_comm X]
    exact add_le_add hc.2 hM.2
  change (((CA.lo * CB.lo + M.lo) / (SA.hi * SB.hi) : ℚ) : ℝ) ≤ _ ∧
    _ ≤ (((CA.hi * CB.hi + M.hi) / (SA.lo * SB.lo) : ℚ) : ℝ)
  rw [Rat.cast_div, Rat.cast_div]
  have hD : 0 < sinh A * sinh B := hP.trans_le hs.1
  exact ⟨(div_le_div_of_nonneg_left hN hD hs.2).trans
      (div_le_div_of_nonneg_right hNlo hD.le),
    (div_le_div_of_nonneg_left (hN.trans hNlo) hP hs.1).trans
      (div_le_div_of_nonneg_right hNhi hP.le)⟩

/-- The two rational coefficients bound the ordinary and absolute terms
of the real two-path score. -/
def scoreUpper (R P S : Interval) (cz cw sz sw : ℚ) : ℚ :=
  (R.hi * P.hi - S.lo) * cz * cw +
    max (P.hi - R.lo * S.lo) (R.hi * S.hi - P.lo) * sz * sw

/-- Soundness of the interval evaluation of the real score at the lower
twist endpoints. The inputs are the seam interval, the two half-length
products, and upper bounds for the four hyperbolic factors. -/
theorem score_le_upper {r p q z w : ℝ} {R P S : Interval} {cz cw sz sw : ℚ}
    (hr : 1 ≤ r) (hq : 0 ≤ q) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hR : R.contains r) (hP : P.contains (cosh p * cosh q))
    (hS : S.contains (sinh p * sinh q)) (hS₀ : 0 ≤ S.lo)
    (hcz : cosh z ≤ (cz : ℝ)) (hcw : cosh w ≤ (cw : ℝ))
    (hsz : sinh z ≤ (sz : ℝ)) (hsw : sinh w ≤ (sw : ℝ)) :
    TwoPath.score r p q z w ≤ (scoreUpper R P S cz cw sz sw : ℝ) := by
  let pp := cosh p * cosh q
  let ss := sinh p * sinh q
  have hpp : 0 ≤ pp := mul_nonneg (Real.cosh_pos _).le (Real.cosh_pos _).le
  have hlo : 0 ≤ (S.lo : ℝ) := by exact_mod_cast hS₀
  have hss : 0 ≤ ss := hlo.trans hS.1
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hRhi : 0 ≤ (R.hi : ℝ) := hr₀.trans hR.2
  have hrp := mul_le_mul hR.2 hP.2 hpp hRhi
  have hrs₁ := mul_le_mul hR.1 hS.1 hlo hr₀
  have hrs₂ := mul_le_mul hR.2 hS.2 hss hRhi
  have hu : r * pp - ss ≤ (R.hi : ℝ) * P.hi - S.lo := sub_le_sub hrp hS.1
  have hv : |pp - r * ss| ≤ max ((P.hi : ℝ) - R.lo * S.lo) ((R.hi : ℝ) * S.hi - P.lo) := by
    rw [abs_le]
    constructor
    · have hd := sub_le_sub hrs₂ hP.1
      linarith only [hd, le_max_right ((P.hi : ℝ) - R.lo * S.lo) ((R.hi : ℝ) * S.hi - P.lo)]
    · exact (sub_le_sub hP.2 hrs₁).trans (le_max_left _ _)
  have hcoeff : 0 ≤ r * pp - ss := by
    apply sub_nonneg.mpr
    exact (mul_le_mul (Real.sinh_lt_cosh p).le (Real.sinh_lt_cosh q).le
      (Real.sinh_nonneg_iff.mpr hq) (Real.cosh_pos p).le).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hr hpp)
  have huc := mul_le_mul hu hcz (Real.cosh_pos z).le (hcoeff.trans hu)
  have hucs := mul_le_mul huc hcw (Real.cosh_pos w).le
    (mul_nonneg (hcoeff.trans hu) ((Real.cosh_pos z).le.trans hcz))
  have hvs := mul_le_mul hv hsz (Real.sinh_nonneg_iff.mpr hz) ((abs_nonneg _).trans hv)
  have hvss := mul_le_mul hvs hsw (Real.sinh_nonneg_iff.mpr hw)
    (mul_nonneg ((abs_nonneg _).trans hv) ((Real.sinh_nonneg_iff.mpr hz).trans hsz))
  unfold scoreUpper
  push_cast
  exact add_le_add hucs hvss

end Bolza.KYFiniteReplay.TwoPathIntervals

#print axioms Bolza.KYFiniteReplay.TwoPathIntervals.product_contains
#print axioms Bolza.KYFiniteReplay.TwoPathIntervals.seamBounds_contains
#print axioms Bolza.KYFiniteReplay.TwoPathIntervals.score_le_upper
