/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! An elementary bound on the KY chamber.
The lower inverse-coordinate bound, upper Euler-row bound, and normalization
enclosure are explicit hypotheses. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYChamberBeltramiCap

private theorem radius_le {s : ℝ} (hs : 0 ≤ s) (hr : s ^ 2 ≤ 2 - Real.sqrt 3) :
    s ≤ 0.52 := by
  have hroot : (1.73 : ℝ) ≤ Real.sqrt 3 :=
    (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  apply (sq_le_sq₀ hs (by norm_num)).mp
  nlinarith only [hr, hroot]

/-- The two scalar estimates follow from the geometric-series bounds
for the lower and upper Euler row norms and the marked value of `C`. -/
theorem bounds_of_row_norms {s x H U C : ℝ} (hs : 0 ≤ s) (hr : s ^ 2 ≤ 2 - Real.sqrt 3)
    (hH : 0 < H) (hH₁ : H ≤ 1 + s ^ 4 / (28 * (1 - s ^ 4)))
    (hU : 1 - s ^ 4 / (12 * (1 - s ^ 4)) ≤ U)
    (hC : 0 < C) (hC₂ : C ^ 2 ≤ 9.9) (hx : x = s * (U / H) ^ 2 / C) :
    0.312 * s ≤ x ∧ H ^ 4 ≤ 1 + 0.155 * s ^ 4 := by
  let u := s ^ 4
  let a : ℝ := 1 / (28 * (1 - 0.0719))
  let b : ℝ := 1 / (12 * (1 - 0.0719))
  have hroot : (1.732 : ℝ) ≤ Real.sqrt 3 :=
    (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hs₂ : s ^ 2 ≤ 0.268 := by linarith only [hr, hroot]
  have hu : 0 ≤ u := pow_nonneg hs _
  have hu₁ : u ≤ 0.0719 := by
    have h := pow_le_pow_left₀ (sq_nonneg s) hs₂ 2
    rw [← pow_mul] at h
    exact h.trans (by norm_num)
  have hH' : H ≤ 1 + a * u := hH₁.trans (add_le_add_right (calc
      u / (28 * (1 - u)) ≤ u / (28 * (1 - 0.0719)) :=
        div_le_div_of_nonneg_left hu (by norm_num) (by linarith only [hu₁])
      _ = a * u := by dsimp only [a]; ring) 1)
  have hU' : 1 - b * u ≤ U := (sub_le_sub_left (calc
      u / (12 * (1 - u)) ≤ u / (12 * (1 - 0.0719)) :=
        div_le_div_of_nonneg_left hu (by norm_num) (by linarith only [hu₁])
      _ = b * u := by dsimp only [b]; ring) 1).trans hU
  have hHmax : H ≤ 1 + a * 0.0719 :=
    hH'.trans (add_le_add_right (mul_le_mul_of_nonneg_left hu₁ (show 0 ≤ a by norm_num [a])) 1)
  have hUmin : 1 - b * 0.0719 ≤ U :=
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hu₁ (show 0 ≤ b by norm_num [b])) 1).trans hU'
  have hCmax : C ≤ 3.14643 :=
    (sq_le_sq₀ hC.le (by norm_num)).mp (hC₂.trans (by norm_num))
  have hRatio : 0.312 * C ≤ (U / H) ^ 2 := by
    rw [div_pow]
    apply (le_div_iff₀ (pow_pos hH 2)).mpr
    calc
      _ ≤ (0.312 * 3.14643) * (1 + a * 0.0719) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hCmax (by norm_num))
          (pow_le_pow_left₀ hH.le hHmax 2) (sq_nonneg _) (by norm_num)
      _ ≤ (1 - b * 0.0719) ^ 2 := by norm_num [a, b]
      _ ≤ U ^ 2 := pow_le_pow_left₀ (by norm_num [b]) hUmin 2
  constructor
  · rw [hx]
    apply (le_div_iff₀ hC).mpr
    rw [mul_comm (0.312 : ℝ) s, mul_assoc]
    exact mul_le_mul_of_nonneg_left hRatio hs
  · have hu₂ := pow_le_pow_left₀ hu hu₁ 2
    have hu₃ := pow_le_pow_left₀ hu hu₁ 3
    have hLinear : 4 * a + 6 * a ^ 2 * u + 4 * a ^ 3 * u ^ 2 + a ^ 4 * u ^ 3 ≤ 0.155 := by
      norm_num [a]
      linarith only [hu₁, hu₂, hu₃]
    calc
      _ ≤ (1 + a * u) ^ 4 := pow_le_pow_left₀ hH.le hH' 4
      _ = 1 + u * (4 * a + 6 * a ^ 2 * u + 4 * a ^ 3 * u ^ 2 + a ^ 4 * u ^ 3) := by ring
      _ ≤ 1 + u * 0.155 := add_le_add_right (mul_le_mul_of_nonneg_left hLinear hu) 1
      _ = 1 + 0.155 * s ^ 4 := by rw [mul_comm u, show u = s ^ 4 from rfl]

/-- Here `s = |z|`, `x = |ζ|²` and `L = |lowerEuler (z⁴)|⁴`. -/
theorem chamber_factor_le_one {s x L : ℝ} (hs : 0 ≤ s) (hr : s ^ 2 ≤ 2 - Real.sqrt 3)
    (hx : 0.312 * s ≤ x) (hx₁ : x ≤ 1) (hL : 0 ≤ L) (hL₁ : L ≤ 1 + 0.155 * s ^ 4) :
    (1 - x) ^ 2 * L * (1 + s ^ 2) ≤ 1 := by
  let A := (1 - 0.312 * s) ^ 2 * (1 + s ^ 2)
  let E := 0.155 * s ^ 4
  have hs₁ := radius_le hs hr
  have hs₃ := pow_le_pow_left₀ hs hs₁ 3
  have hE : 0 ≤ E := mul_nonneg (by norm_num) (pow_nonneg hs _)
  have hCubic : -0.624 + 1.097344 * s - 0.624 * s ^ 2 + 0.252344 * s ^ 3 ≤ 0 := by
    nlinarith only [hs₁, hs₃, sq_nonneg s]
  have hAE : A + E ≤ 1 := by
    have hExpand : A + E - 1 =
        s * (-0.624 + 1.097344 * s - 0.624 * s ^ 2 + 0.252344 * s ^ 3) := by
      dsimp only [A, E]
      ring
    linarith only [hExpand, mul_nonpos_of_nonneg_of_nonpos hs hCubic]
  have hA : 0 ≤ A := mul_nonneg (sq_nonneg _) (by linarith only [sq_nonneg s])
  have hA₁ : A ≤ 1 := by linarith only [hAE, hE]
  have hX : (1 - x) ^ 2 ≤ (1 - 0.312 * s) ^ 2 :=
    (sq_le_sq₀ (sub_nonneg.mpr hx₁) (sub_nonneg.mpr (hx.trans hx₁))).mpr (sub_le_sub_left hx _)
  calc
    _ ≤ (1 - 0.312 * s) ^ 2 * L * (1 + s ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hX hL)
        (by linarith only [sq_nonneg s])
    _ = A * L := by dsimp only [A]; ring
    _ ≤ A * (1 + E) := mul_le_mul_of_nonneg_left hL₁ hA
    _ ≤ A + E := by
      rw [mul_add, mul_one]
      exact add_le_add_right (mul_le_of_le_one_left hE hA₁) A
    _ ≤ 1 := hAE

/-- Given the chamber readout and the normalization enclosure, the
chamber factor gives the cap required by `NativeBeltramiCap`. -/
theorem normalized_cap {s x L n S : ℝ} (hs : 0 ≤ s) (hr : s ^ 2 ≤ 2 - Real.sqrt 3)
    (hx : 0.312 * s ≤ x) (hx₁ : x ≤ 1) (hL : 0 ≤ L) (hL₁ : L ≤ 1 + 0.155 * s ^ 4)
    (hn : 0 < n) (hn₁ : 1 ≤ 0.378 * n)
    (hS : S = 2 * ((1 - x) ^ 2 * L * (1 + s ^ 2)) ^ 2 / n ^ 2) :
    S ≤ 2 * (0.378 : ℝ) ^ 2 := by
  have hFactor := chamber_factor_le_one hs hr hx hx₁ hL hL₁
  have hPos : 0 ≤ (1 - x) ^ 2 * L * (1 + s ^ 2) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hL) (by linarith only [sq_nonneg s])
  have hSq := pow_le_pow_left₀ hPos hFactor 2
  have hNSq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hn₁ 2
  rw [mul_pow] at hNSq
  rw [hS]
  apply (div_le_iff₀ (pow_pos hn 2)).mpr
  linarith only [hSq, hNSq]

end Bolza.KYBall.KYChamberBeltramiCap

#print axioms Bolza.KYBall.KYChamberBeltramiCap.bounds_of_row_norms
#print axioms Bolza.KYBall.KYChamberBeltramiCap.chamber_factor_le_one
#print axioms Bolza.KYBall.KYChamberBeltramiCap.normalized_cap
