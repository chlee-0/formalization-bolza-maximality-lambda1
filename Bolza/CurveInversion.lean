/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.Octahedral
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace Bolza.CurveInversion
open Complex

/-- Affine-chart identity; extension over branch points is a separate surface task. -/
theorem reciprocal_polynomial (x : ℂ) (hx : x ≠ 0) :
    (1 / x) ^ 5 - 1 / x = -(x ^ 5 - x) / x ^ 6 := by
  field_simp [hx]
  <;> ring

theorem unphased_lift_negated (x y : ℂ) (hx : x ≠ 0) (hcurve : y ^ 2 = x ^ 5 - x) :
    (y / x ^ 3) ^ 2 = -((1 / x) ^ 5 - 1 / x) := by
  rw [div_pow, hcurve, reciprocal_polynomial x hx]
  field_simp [hx]
  <;> ring

/-- On the stated curve, the holomorphic lift requires a factor i. -/
theorem phased_lift_on_curve (x y : ℂ) (hx : x ≠ 0) (hcurve : y ^ 2 = x ^ 5 - x) :
    (I * y / x ^ 3) ^ 2 = (1 / x) ^ 5 - 1 / x := by
  rw [div_pow, mul_pow, I_sq, hcurve, reciprocal_polynomial x hx]
  field_simp [hx]
  <;> ring

/-- This lift squares to the hyperelliptic involution, rather than the identity. -/
theorem phased_lift_square (x y : ℂ) (hx : x ≠ 0) :
    (1 / (1 / x), I * (I * y / x ^ 3) / (1 / x) ^ 3) = (x, -y) := by
  apply Prod.ext
  · simp
  · calc
      _ = I ^ 2 * y := by field_simp [hx]
      _ = -y := by rw [I_sq]; ring

theorem unphased_lift_not_on_curve (x y : ℂ) (hx : x ≠ 0)
    (hbranch : x ^ 5 - x ≠ 0) (hcurve : y ^ 2 = x ^ 5 - x) :
    (y / x ^ 3) ^ 2 ≠ (1 / x) ^ 5 - 1 / x := by
  intro he
  have hn := unphased_lift_negated x y hx hcurve
  have hz : (1 / x) ^ 5 - 1 / x = 0 := by
    linear_combination -(1 / 2 : ℂ) * he + (1 / 2 : ℂ) * hn
  rw [reciprocal_polynomial x hx] at hz
  have hp : -(x ^ 5 - x) = 0 := (div_eq_zero_iff).mp hz |>.resolve_right (pow_ne_zero 6 hx)
  exact hbranch (neg_eq_zero.mp hp)

/-- Coefficient of z^k dz²/(z⁵-z). -/
def q (k : Fin 3) (z : ℂ) : ℂ := z ^ (k : ℕ) / (z ^ 5 - z)

/-- Actual rational quadratic-differential pullback under z↦1/z, whose derivative
squared is 1/z⁴. This checks the source half-turn character independently. -/
theorem q_inversion (k : Fin 3) (z : ℂ) (hz : z ≠ 0) (hp : z ^ 5 - z ≠ 0) :
    q k (1 / z) / z ^ 4 = -q (![2, 1, 0] k) z := by
  fin_cases k <;> simp only [q]
  all_goals rw [reciprocal_polynomial z hz]
  all_goals field_simp [hz, hp]
  all_goals norm_num
  all_goals ring

def v (k : Fin 3) (z : ℂ) : ℂ :=
  ![q 0 z - q 2 z, I * (q 0 z + q 2 z), 2 * q 1 z] k

theorem v_inversion (k : Fin 3) (z : ℂ) (hz : z ≠ 0) (hp : z ^ 5 - z ≠ 0) :
    v k (1 / z) / z ^ 4 = (Bolza.Octahedral.charX k : ℂ) * v k z := by
  have h0 := q_inversion 0 z hz hp
  have h1 := q_inversion 1 z hz hp
  have h2 := q_inversion 2 z hz hp
  norm_num at h0 h1 h2
  fin_cases k <;> simp [v, Bolza.Octahedral.charX, sub_div, add_div, mul_div_assoc,
    h0, h1, h2] <;> ring

theorem v_negation (k : Fin 3) (z : ℂ) (hp : z ^ 5 - z ≠ 0) :
    v k (-z) = (Bolza.Octahedral.charZ k : ℂ) * v k z := by
  have he : (-z) ^ 5 - (-z) = -(z ^ 5 - z) := by ring
  fin_cases k <;> dsimp [v, q, Bolza.Octahedral.charZ]
  all_goals rw [he]
  all_goals field_simp [hp]
  all_goals norm_num
  all_goals ring

def mobiusCycle (z : ℂ) : ℂ := -(z - I) / (z + I)

theorem cycle_denominator_nonzero (z : ℂ) (hp : z ^ 5 - z ≠ 0) : z + I ≠ 0 := by
  intro he
  have hz : z = -I := by linear_combination he
  subst z
  norm_num [neg_pow, pow_succ, I_mul_I] at hp

theorem cycle_polynomial (z : ℂ) (hs : z + I ≠ 0) :
    (mobiusCycle z) ^ 5 - mobiusCycle z = 8 * I * (z ^ 5 - z) / (z + I) ^ 6 := by
  dsimp [mobiusCycle]
  field_simp [hs]
  all_goals ring_nf
  all_goals norm_num

/-- The source's three-cycle on the stated rational coefficients, with the
chart Jacobian squared written explicitly as -4/(z+i)^4. -/
theorem v_cycle (k : Fin 3) (z : ℂ) (hp : z ^ 5 - z ≠ 0) :
    v k (mobiusCycle z) * (-4 / (z + I) ^ 4) = ![-v 2 z, v 0 z, -v 1 z] k := by
  have hs := cycle_denominator_nonzero z hp
  fin_cases k <;> dsimp [v, q]
  all_goals rw [cycle_polynomial z hs]
  all_goals dsimp [mobiusCycle]
  all_goals field_simp [hs, hp, I_ne_zero]
  all_goals ring_nf
  all_goals norm_num

/-- A point away from all branch points checks both the corrected lift and the
failure of the printed unphased map on the actual affine curve. -/
theorem curve_model :
    let y : ℂ := (Real.sqrt 30 : ℝ)
    y ^ 2 = (2 : ℂ) ^ 5 - 2 ∧
      (I * y / (2 : ℂ) ^ 3) ^ 2 = (1 / (2 : ℂ)) ^ 5 - 1 / 2 ∧
      (y / (2 : ℂ) ^ 3) ^ 2 ≠ (1 / (2 : ℂ)) ^ 5 - 1 / 2 := by
  dsimp
  have hy : (Real.sqrt 30 : ℂ) ^ 2 = 30 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 30 by norm_num)
  have hc : (Real.sqrt 30 : ℂ) ^ 2 = (2 : ℂ) ^ 5 - 2 := by norm_num; exact hy
  exact ⟨hc, phased_lift_on_curve 2 _ (by norm_num) hc,
    unphased_lift_not_on_curve 2 _ (by norm_num) (by norm_num) hc⟩

end Bolza.CurveInversion
