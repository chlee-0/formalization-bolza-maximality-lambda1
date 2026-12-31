/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonResidualTrial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The right-angled octagon trial in the vertex-axis coordinates used for integration. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.OctagonTrialCoordinates

open OctagonResidualTrial (radiusSq omega value polynomial)

def inradiusSq : ℝ := 1 / Real.sqrt 2

theorem inradiusSq_pos : 0 < inradiusSq :=
  one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))

theorem inradiusSq_lt_one : inradiusSq < 1 := by
  have h : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  unfold inradiusSq
  exact (div_lt_iff₀ (zero_lt_one.trans h)).2 (by simpa using h)

/-- Rotate a Klein point from vertex axes to side normals and divide
both coordinates by the Klein inradius. -/
def sideCoordinates (x y : ℝ) : ℝ × ℝ :=
  let c := Real.cos (Real.pi / 8)
  let t := Real.sin (Real.pi / 8)
  let r := Real.sqrt inradiusSq
  ((c * x + t * y) / r, (c * y - t * x) / r)

private theorem invSqrt_eq : inradiusSq = Real.sqrt 2 / 2 := by
  unfold inradiusSq
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  apply (div_eq_div_iff (Real.sqrt_pos.mpr (by norm_num)).ne' (by norm_num : (2 : ℝ) ≠ 0)).mpr
  nlinarith only [h]

private theorem trig_data :
    let c := Real.cos (Real.pi / 8)
    let t := Real.sin (Real.pi / 8)
    c ^ 2 + t ^ 2 = 1 ∧ c ^ 2 - t ^ 2 = inradiusSq ∧ 2 * c * t = inradiusSq := by
  dsimp only
  have hθ : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  have hc := Real.cos_two_mul' (Real.pi / 8)
  have ht := Real.sin_two_mul (Real.pi / 8)
  rw [hθ, Real.cos_pi_div_four, ← invSqrt_eq] at hc
  rw [hθ, Real.sin_pi_div_four, ← invSqrt_eq] at ht
  exact ⟨(add_comm _ _).trans (Real.sin_sq_add_cos_sq _), hc.symm, by
    linear_combination -ht⟩

theorem radiusSq_sideCoordinates (x y : ℝ) :
    radiusSq (sideCoordinates x y).1 (sideCoordinates x y).2 =
      Real.sqrt 2 * (x ^ 2 + y ^ 2) := by
  let c := Real.cos (Real.pi / 8)
  let t := Real.sin (Real.pi / 8)
  let r := Real.sqrt inradiusSq
  have hr := Real.sq_sqrt inradiusSq_pos.le
  have hsum : c ^ 2 + t ^ 2 = 1 := trig_data.1
  change ((c * x + t * y) / r) ^ 2 + ((c * y - t * x) / r) ^ 2 = _
  rw [div_pow, div_pow, ← add_div, show r ^ 2 = inradiusSq from hr,
    show (c * x + t * y) ^ 2 + (c * y - t * x) ^ 2 = x ^ 2 + y ^ 2 by
      linear_combination (x ^ 2 + y ^ 2) * hsum]
  rw [inradiusSq, div_div_eq_mul_div, div_one, mul_comm]

theorem omega_sideCoordinates (x y : ℝ) :
    omega (sideCoordinates x y).1 (sideCoordinates x y).2 =
      (x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4) ^ 2 / 4 := by
  let c := Real.cos (Real.pi / 8)
  let t := Real.sin (Real.pi / 8)
  let r := Real.sqrt inradiusSq
  let u := (c * x + t * y) / r
  let v := (c * y - t * x) / r
  have hr : r ^ 2 = inradiusSq := Real.sq_sqrt inradiusSq_pos.le
  have hc : c ^ 2 - t ^ 2 = inradiusSq := trig_data.2.1
  have ht : 2 * c * t = inradiusSq := trig_data.2.2
  have huv : u * v = x * y - (x ^ 2 - y ^ 2) / 2 := by
    dsimp only [u, v]
    rw [div_mul_div_comm, ← pow_two, hr, div_eq_iff inradiusSq_pos.ne']
    linear_combination (x * y) * hc - ((x ^ 2 - y ^ 2) / 2) * ht
  have hd : u ^ 2 - v ^ 2 = x ^ 2 - y ^ 2 + 2 * x * y := by
    dsimp only [u, v]
    rw [div_pow, div_pow, ← sub_div, hr, div_eq_iff inradiusSq_pos.ne']
    linear_combination (x ^ 2 - y ^ 2) * hc + 2 * x * y * ht
  change u ^ 2 * v ^ 2 * (u ^ 2 - v ^ 2) ^ 2 = _
  rw [← mul_pow, huv, hd]
  ring

/-- Evaluating the side-normal polynomial in the vertex chart gives the
trial expression used in the integration triangle. -/
theorem value_sideCoordinates (x y : ℝ) :
    value (sideCoordinates x y).1 (sideCoordinates x y).2 =
      (1 - (x ^ 2 + y ^ 2)) ^ (3 / 4 : ℝ) *
        polynomial (Real.sqrt 2 * (x ^ 2 + y ^ 2))
          ((x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4) ^ 2 / 4) := by
  have hd : Real.sqrt 2 * (x ^ 2 + y ^ 2) / Real.sqrt 2 = x ^ 2 + y ^ 2 := by
    rw [mul_comm, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (by norm_num)).ne']
  simp only [value, radiusSq_sideCoordinates, omega_sideCoordinates, hd]

/-- The two noncentral octant vertices of the source figure lie on
the same side-normal wall. Their common Klein radius is
`√(1 - (√2 - 1)^2)`. -/
theorem octant_vertices_on_side :
    let v := Real.sqrt (1 - (Real.sqrt 2 - 1) ^ 2)
    (sideCoordinates v 0).1 = 1 ∧
      (sideCoordinates (v / Real.sqrt 2) (v / Real.sqrt 2)).1 = 1 := by
  let q := Real.sqrt 2
  let v := Real.sqrt (1 - (q - 1) ^ 2)
  let c := Real.cos (Real.pi / 8)
  let t := Real.sin (Real.pi / 8)
  have hq : q ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hqone : 1 < q := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hv : v ^ 2 = 1 - (q - 1) ^ 2 := by
    apply Real.sq_sqrt
    nlinarith only [hq, hqone]
  have hc : c ^ 2 = (1 + inradiusSq) / 2 := by
    have hsum : c ^ 2 + t ^ 2 = 1 := trig_data.1
    have hsub : c ^ 2 - t ^ 2 = inradiusSq := trig_data.2.1
    linarith only [hsum, hsub]
  have hcpos : 0 < c := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcvSq : (c * v) ^ 2 = inradiusSq := by
    rw [mul_pow, hc, hv, show inradiusSq = q / 2 from invSqrt_eq]
    linear_combination -(q / 4) * hq
  have hcv : c * v = Real.sqrt inradiusSq := by
    rw [← hcvSq, Real.sqrt_sq (mul_nonneg hcpos.le (Real.sqrt_nonneg _))]
  have hangle : c = (c + t) / q := by
    have h := Real.cos_sub (Real.pi / 4) (Real.pi / 8)
    rw [show Real.pi / 4 - Real.pi / 8 = Real.pi / 8 by ring,
      Real.cos_pi_div_four, Real.sin_pi_div_four, ← invSqrt_eq] at h
    calc
      c = inradiusSq * c + inradiusSq * t := h
      _ = (c + t) / q := by unfold inradiusSq q; ring
  have hn : Real.sqrt inradiusSq ≠ 0 := (Real.sqrt_pos.mpr inradiusSq_pos).ne'
  change (c * v + t * 0) / Real.sqrt inradiusSq = 1 ∧
    (c * (v / q) + t * (v / q)) / Real.sqrt inradiusSq = 1
  constructor
  · simp only [mul_zero, add_zero, hcv, div_self hn]
  · rw [show c * (v / q) + t * (v / q) = ((c + t) / q) * v by ring,
      ← hangle, hcv, div_self hn]

end Bolza.KYBall.OctagonTrialCoordinates

#print axioms Bolza.KYBall.OctagonTrialCoordinates.radiusSq_sideCoordinates
#print axioms Bolza.KYBall.OctagonTrialCoordinates.omega_sideCoordinates
#print axioms Bolza.KYBall.OctagonTrialCoordinates.value_sideCoordinates
#print axioms Bolza.KYBall.OctagonTrialCoordinates.octant_vertices_on_side
