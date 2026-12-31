/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Assembly
import Bolza.KYBall.FinalAlgebra

noncomputable section

namespace Bolza.KYBall.JoinArithmetic

private theorem splitting_gain {t k a : ℝ}
    (htR : t ≤ 3 / 10)
    (hk : 0 ≤ k) (hkCap : k ≤ 0.535 * t) (ha : a < -2) :
    84 / 25 < -(1 - k ^ 2) * Real.sqrt 3 * a := by
  have hk161 : k < 161 / 1000 := by linarith only [hkCap, htR]
  have hc : (974 / 1000 : ℝ) < 1 - k ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hk161) (show 0 < 161 / 1000 + k by linarith)]
  have hs : (173 / 100 : ℝ) < Real.sqrt 3 := by
    by_contra! h
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num),
      mul_nonneg (sub_nonneg.mpr h)
        (show 0 ≤ 173 / 100 + Real.sqrt 3 by positivity)]
  have hc0 : 0 < 1 - k ^ 2 := by linarith only [hc]
  have hprod := (mul_lt_mul_of_pos_right hc (show (0 : ℝ) < 173 / 100 by norm_num)).trans
    (mul_lt_mul_of_pos_left hs hc0)
  have hpos : 0 < (1 - k ^ 2) * Real.sqrt 3 :=
    mul_pos (by linarith only [hc]) (by positivity)
  have hgain := mul_lt_mul_of_pos_right (show 2 < -a by linarith only [ha]) hpos
  nlinarith only [hprod, hgain]

private theorem combine_at_budget {r s c a D J β X ux uy δ ey : ℝ}
    (hr : 0 < r) (hrMax : r ≤ 9 / 100)
    (hD : D < 1.779) (hJ : J < 0.2425)
    (hlo : -(D + 3 * J) / 2 ≤ β) (hhi : β ≤ (D + 3 * J) / 4)
    (hX : X = r - s ^ 2) (hx : |ux| ≤ δ * X) (hy : |uy| ≤ δ * s ^ 2) :
    (345 / 1000 - 155 / 100 * r - 35 / 100 * s) * r -
        222 / 100 * s ^ 2 - c * Real.sqrt 3 * a * ey - 28 / 10 * δ * r <
      -(c * (Real.sqrt 3 * a * ey) + ((D + 3 * J - 9 / (4 * Real.pi)) * r +
        β * (ux + uy)) - (2.218 - 1.17 * r) * (X - ux / 2) +
        (0.35 * s + 0.59 * δ) * r + (0.081 + 0.38 * r + 0.47 * δ) * r) := by
  let g : ℝ := 2.218 - 1.17 * r
  let leading : ℝ := (D + 3 * J - 9 / (4 * Real.pi)) * r + β * (ux + uy)
  let split : ℝ := c * (Real.sqrt 3 * a * ey)
  let E : ℝ := split + leading - g * (X - ux / 2) + (0.35 * s + 0.59 * δ) * r
  let M : ℝ := (0.081 + 0.38 * r + 0.47 * δ) * r
  have h :=
    FinalAlgebra.combine (c := 1) (a := c * a) (ey := ey) (Δ := -(E + M))
      (lam := 1) (M := D + 3 * J) (g := g) (Q := 1 + M + E) (refMass := 1 + M)
      (mass := 1) (energy := leading) (moment := 0) (trWB := split)
      hr hrMax (by linarith only [hD]) (by linarith only [hJ]) rfl hlo hhi
      (by dsimp [g]; ring) hX hx hy (by dsimp [split]; ring)
      (by dsimp [E]; ring_nf <;> exact le_rfl)
      (by dsimp [M]; ring_nf <;> exact le_rfl)
      (by dsimp [leading]; ring)
      (by ring_nf <;> exact le_rfl)
  change _ < -(E + M)
  simp only [one_mul] at h
  convert h using 1 <;> ring

private theorem selected_gain {r s a δ ey : ℝ}
    (hr : 0 ≤ r) (ha : 84 / 25 < a)
    (hchoice : if s ≤ 5 * r / 6 then δ = 0 ∧ ey = 0 else δ = 1 ∧ ey = s) :
    84 / 25 * max 0 (s - 5 * r / 6) ≤ a * ey - 28 / 10 * δ * r := by
  split at hchoice
  next hs =>
    rw [hchoice.1, hchoice.2, max_eq_left (sub_nonpos.mpr hs)]
    ring_nf <;> exact le_rfl
  next hs =>
    have hqs : 5 * r / 6 ≤ s := le_of_lt (lt_of_not_ge hs)
    have hs0 : 0 ≤ s := by linarith only [hr, hqs]
    rw [hchoice.1, hchoice.2, max_eq_right (sub_nonneg.mpr hqs)]
    nlinarith only [mul_le_mul_of_nonneg_right ha.le hs0]

/-- The final KY arithmetic at the weight already selected by the interface. -/
theorem final_arithmetic : Assembly.FinalArithmetic := by
  intro t s k alpha D J β X ux uy δ ey ht htR hs hX hrad hk hkCap _ ha hD hJ hlo hhi hx hy he
  have hr : 0 < t ^ 2 := pow_pos ht 2
  have hrMax : t ^ 2 ≤ (9 / 100 : ℝ) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr htR) (show 0 ≤ 3 / 10 + t by linarith)]
  have hst : s ≤ t := by
    apply le_of_not_gt
    intro h
    nlinarith only [hrad, hX,
      mul_pos (sub_pos.mpr h) (show 0 < s + t by linarith)]
  have hgain := selected_gain hr.le (splitting_gain htR hk hkCap ha) he
  have hmargin := FinalAlgebraMinimum.minimum_margin hr.le hrMax hs (hst.trans htR)
  have hbound := combine_at_budget (c := 1 - k ^ 2) (a := alpha) (ey := ey)
    hr hrMax hD hJ hlo hhi (by linarith only [hrad]) hx hy
  have hpos := mul_pos (show (0 : ℝ) < 95 / 10000 by norm_num) hr
  nlinarith only [hgain, hmargin, hbound, hpos]

end Bolza.KYBall.JoinArithmetic
