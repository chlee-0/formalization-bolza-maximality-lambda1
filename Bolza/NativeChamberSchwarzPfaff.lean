/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexEulerIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Pfaff's substitution for the actual normalized Euler integral. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeChamberSchwarzPfaff

open Real Set
open ThinPartVertexEulerIntegral (base_pos integrand euler)
open ThinPartVertexBetaMoments (kernel beta beta_eq_gamma)

theorem right_half_cpow_mul (x y r : ℂ) (hx : 0 < x.re) (hy : 0 < y.re) :
    (x*y)^r = x^r*y^r := by
  have hx₀ : x ≠ 0 := by intro h; simpa [h] using hx
  have hy₀ : y ≠ 0 := by intro h; simpa [h] using hy
  have hLower (t : ℂ) (ht : 0 < t.re) : -(π/2) < t.arg := by
    apply lt_of_le_of_ne (Complex.neg_pi_div_two_le_arg_iff.2 (Or.inl ht.le))
    intro h
    exact ht.ne' (Complex.arg_eq_neg_pi_div_two_iff.1 h.symm).1
  have hUpper (t : ℂ) (ht : 0 < t.re) : t.arg ≤ π/2 :=
    Complex.arg_le_pi_div_two_iff.2 (Or.inl ht.le)
  have hSum : x.arg+y.arg ∈ Ioc (-π) π :=
    ⟨by linarith [hLower x hx, hLower y hy], by linarith [hUpper x hx, hUpper y hy]⟩
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hx₀ hy₀), Complex.cpow_def_of_ne_zero hx₀,
    Complex.cpow_def_of_ne_zero hy₀, Complex.log_mul hx₀ hy₀ hSum, add_mul, Complex.exp_add]

/-- For the actual complex Euler integral, reflection of the Beta variable
chooses the principal powers on the same Euler half-plane. -/
theorem euler_pfaff (a b c : ℝ) (w : ℂ) (hb : 0 < b) (hc : 0 < c-b)
    (hw : w.re < 1) :
    euler a b c w = (1-w)^(-(a:ℂ)) * euler a (c-b) c (w/(w-1)) := by
  have hD : 0 < (1-w).re := by simpa only [Complex.sub_re, Complex.one_re] using sub_pos.mpr hw
  have hD₀ : (1-w : ℂ) ≠ 0 := by intro h; simpa [h] using hD
  have hw₀ : w-1 ≠ 0 := by
    intro h
    exact hD₀ (sub_eq_zero.mpr (sub_eq_zero.mp h).symm)
  have hs : (w/(w-1)).re < 1 := by
    have hIdentity : w/(w-1) = 1-(1-w)⁻¹ := by
      rw [inv_eq_one_div]
      field_simp [hw₀, hD₀] <;> ring
    rw [hIdentity, Complex.sub_re, Complex.one_re, Complex.inv_re]
    have hp := div_pos hD (Complex.normSq_pos.mpr hD₀)
    linarith
  let F : ℝ → ℂ := integrand a b c w
  have hBeta : beta (c-b) (c-(c-b)) = beta b (c-b) := by
    rw [show c-(c-b)=b by ring, beta_eq_gamma _ _ hc hb, beta_eq_gamma _ _ hb hc]
    rw [add_comm (c-b) b, mul_comm (Gamma (c-b)) (Gamma b)]
  have hReflect : (∫ t in (0:ℝ)..1, F t) = ∫ t in (0:ℝ)..1, F (1-t) := by
    simpa using (intervalIntegral.integral_comp_sub_left F (a := (0:ℝ)) (b := 1) 1).symm
  unfold euler
  rw [hBeta, ← mul_div_assoc, ← intervalIntegral.integral_const_mul]
  change (∫ t in (0:ℝ)..1, F t) / _ = _
  rw [hReflect]
  apply congrArg (fun y : ℂ => y / (beta b (c-b) : ℂ))
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
  have hBase : 1-((1-t : ℝ):ℂ)*w = (1-w)*(1-(t:ℂ)*(w/(w-1))) := by
    push_cast
    field_simp [hw₀] <;> ring
  have hBaseR : 0 < (1-(t:ℂ)*(w/(w-1))).re := by
    simpa only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using base_pos _ hs _ ht
  dsimp only [F, integrand]
  rw [hBase, right_half_cpow_mul (1-w) _ _ hD hBaseR]
  unfold kernel
  rw [show c-(c-b)=b by ring, sub_sub_cancel]
  simp only [Complex.ofReal_mul]
  ring

end Bolza.NativeChamberSchwarzPfaff

#print axioms Bolza.NativeChamberSchwarzPfaff.right_half_cpow_mul
#print axioms Bolza.NativeChamberSchwarzPfaff.euler_pfaff
