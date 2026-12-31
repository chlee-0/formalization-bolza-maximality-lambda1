/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-! No invariant line in a Bolza eigenspace at or below four: class sums, kernel bounds and margins
of the trace test of `SigmaCapFormula` for the two characters with values `1` and `-1` of the
oriented (2,3,8) group. Used in degree three as `s` times the identity matrix, so that
`RhoCapOrbital.cap_orbital` applies as it stands. The spline enters through the four facts that
`SigmaCapNumerics` proves for it.  -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.LineExclusion

open MeasureTheory Set
open scoped BigOperators

/-- `SigmaCapFormula.kα`. -/
def kα (α x : ℝ) : ℝ := Real.cosh (x / 2) / (Real.cosh x - α)

/-- Three times the elliptic kernel of the character with value `s` at the cones of order 8 and 2. -/
def lineKernel (s x : ℝ) : ℝ :=
  3 * (s / 4 * (kα (Real.sqrt 2 / 2) x + kα (-(Real.sqrt 2 / 2)) x) + 1 / 4 * kα 0 x +
    (1 / 8 + s / 2) * kα (-1) x + 2 / 3 * kα (-(1 / 2)) x)

/-! ### The character -/

/-- A real character with values `1` and `-1` is one at the cone of order three and has one value
at the two other cones. -/
theorem character_values {D : Type*} [Group D] (χ : D →* ℝ) (h : ∀ d, χ d = 1 ∨ χ d = -1)
    {x y z : D} (hy : y ^ 3 = 1) (hxyz : x * y * z = 1) : χ y = 1 ∧ χ z = χ x := by
  have h3 : χ y ^ 3 = 1 := by rw [← map_pow, hy, map_one]
  have hy1 : χ y = 1 := by
    rcases h y with h | h
    · exact h
    · rw [h] at h3; norm_num at h3
  have hm : χ x * χ y * χ z = 1 := by rw [← map_mul, ← map_mul, hxyz, map_one]
  refine ⟨hy1, ?_⟩
  rw [hy1, mul_one] at hm
  rcases h x with hx | hx <;> rw [hx] at hm ⊢ <;> linarith

/-- `SigmaCapClassesElliptic.coneOrder`. -/
def coneOrder : Fin 3 → ℕ := ![8, 3, 2]

private theorem cos_eight (n : ℕ) (a : ℝ) (h : 2 * Real.pi * (n : ℝ) / ((8 : ℕ) : ℝ) = a) :
    Real.cos (2 * Real.pi * (n : ℝ) / ((8 : ℕ) : ℝ)) = Real.cos a := by rw [h]

private theorem cos_third : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

/-- The class sum in the form of `RhoCapCoefficients.sum_character`, with `trace = 3 sⁿ, 3, 3 s`. -/
theorem sum_character (s : ℂ) (hs : s ^ 2 = 1) (J : ℝ → ℂ) :
    (∑ i : Fin 3, ∑ n ∈ Finset.Ico 1 (coneOrder i),
      3 * (![s, 1, s] i) ^ n / (coneOrder i : ℂ) *
        J (Real.cos (2 * Real.pi * (n : ℝ) / (coneOrder i : ℝ)))) =
      3 * (s / 4 * (J (Real.sqrt 2 / 2) + J (-(Real.sqrt 2 / 2))) + 1 / 4 * J 0 +
        (1 / 8 + s / 2) * J (-1) + 2 / 3 * J (-(1 / 2))) := by
  have c1 : Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) = Real.sqrt 2 / 2 := by
    rw [cos_eight 1 (Real.pi / 4) (by push_cast; ring), Real.cos_pi_div_four]
  have c2 : Real.cos (2 * Real.pi * ((2 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) = 0 := by
    rw [cos_eight 2 (Real.pi / 2) (by push_cast; ring), Real.cos_pi_div_two]
  have c3 : Real.cos (2 * Real.pi * ((3 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) = -(Real.sqrt 2 / 2) := by
    rw [cos_eight 3 (Real.pi - Real.pi / 4) (by push_cast; ring), Real.cos_pi_sub,
      Real.cos_pi_div_four]
  have c4 : Real.cos (2 * Real.pi * ((4 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) = -1 := by
    rw [cos_eight 4 Real.pi (by push_cast; ring), Real.cos_pi]
  have c5 : Real.cos (2 * Real.pi * ((5 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) = -(Real.sqrt 2 / 2) := by
    rw [cos_eight 5 (Real.pi / 4 + Real.pi) (by push_cast; ring), Real.cos_add_pi,
      Real.cos_pi_div_four]
  have c6 : Real.cos (2 * Real.pi * ((6 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) = 0 := by
    rw [cos_eight 6 (Real.pi / 2 + Real.pi) (by push_cast; ring), Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  have c7 : Real.cos (2 * Real.pi * ((7 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) = Real.sqrt 2 / 2 := by
    rw [cos_eight 7 (2 * Real.pi - Real.pi / 4) (by push_cast; ring), Real.cos_two_pi_sub,
      Real.cos_pi_div_four]
  have t1 : Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = -(1 / 2) := by
    rw [← cos_third]; congr 1; push_cast; ring
  have t2 : Real.cos (2 * Real.pi * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = -(1 / 2) := by
    rw [← cos_third, ← Real.cos_two_pi_sub (2 * Real.pi / 3)]; congr 1; push_cast; ring
  have w1 : Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = -1 := by
    rw [← Real.cos_pi]; congr 1; push_cast; ring
  have s3 : s ^ 3 = s := by rw [pow_succ, hs, one_mul]
  have s4 : s ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hs, one_pow]
  have s5 : s ^ 5 = s := by rw [pow_succ, s4, one_mul]
  have s6 : s ^ 6 = 1 := by rw [show 6 = 2 * 3 from rfl, pow_mul, hs, one_pow]
  have s7 : s ^ 7 = s := by rw [pow_succ, s6, one_mul]
  rw [Fin.sum_univ_three, show coneOrder 0 = 8 from rfl, show coneOrder 1 = 3 from rfl,
    show coneOrder 2 = 2 from rfl, show Finset.Ico 1 8 = ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) by decide,
    show Finset.Ico 1 3 = ({1, 2} : Finset ℕ) by decide,
    show Finset.Ico 1 2 = ({1} : Finset ℕ) by decide]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, Nat.reduceEqDiff, or_self, not_false_eq_true,
    c1, c2, c3, c4, c5, c6, c7, t1, t2, w1, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, pow_one, one_pow, hs, s3, s4, s5, s6, s7]
  push_cast
  ring

/-! ### Kernel bounds -/

theorem kα_le {α : ℝ} (h : -1 ≤ α) (h1 : α < 1) (x : ℝ) : kα α x ≤ 1 / (1 - α) := by
  have hy : 1 ≤ Real.cosh (x / 2) := Real.one_le_cosh _
  have hx : Real.cosh x = 2 * Real.cosh (x / 2) ^ 2 - 1 := by
    have := Real.cosh_sq (x / 2); have h2 := Real.cosh_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h2; linarith
  rw [kα, hx, div_le_div_iff₀ (by nlinarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.2 hy) (by linarith : (0 : ℝ) ≤ α + 1)]

private theorem root : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

private theorem root_lt : Real.sqrt 2 / 2 < 1 := by nlinarith [root, Real.sqrt_nonneg 2]

/-- The two terms at the angles of 45 and 135 degrees together. -/
theorem kα_pair (x : ℝ) : kα (Real.sqrt 2 / 2) x + kα (-(Real.sqrt 2 / 2)) x =
    Real.cosh (x / 2) * (2 * Real.cosh x / (Real.cosh x ^ 2 - 1 / 2)) := by
  have hu : 1 ≤ Real.cosh x := Real.one_le_cosh x
  have h0 := Real.sqrt_nonneg 2
  have a : Real.cosh x - Real.sqrt 2 / 2 ≠ 0 := by linarith [root_lt]
  have b : Real.cosh x - -(Real.sqrt 2 / 2) ≠ 0 := by
    have : 0 < Real.cosh x - -(Real.sqrt 2 / 2) := by linarith
    exact this.ne'
  have c : Real.cosh x ^ 2 - 1 / 2 =
      (Real.cosh x - Real.sqrt 2 / 2) * (Real.cosh x - -(Real.sqrt 2 / 2)) := by
    linear_combination root
  rw [c, kα, kα, div_add_div _ _ a b, ← mul_div_assoc]
  congr 1
  ring

theorem trivialKernel_le (x : ℝ) : lineKernel 1 x ≤ 289 / 48 := by
  have hu : 1 ≤ Real.cosh x := Real.one_le_cosh x
  have h0 := Real.sqrt_nonneg 2
  have a := kα_le (by linarith : -1 ≤ Real.sqrt 2 / 2) root_lt x
  have b := kα_le (by linarith [root_lt] : -1 ≤ -(Real.sqrt 2 / 2)) (by linarith) x
  have ab : 1 / (1 - Real.sqrt 2 / 2) + 1 / (1 - -(Real.sqrt 2 / 2)) = 4 := by
    have p : 1 - Real.sqrt 2 / 2 ≠ 0 := by linarith [root_lt]
    have q : 1 - -(Real.sqrt 2 / 2) ≠ 0 := by
      have : 0 < 1 - -(Real.sqrt 2 / 2) := by linarith
      exact this.ne'
    rw [div_add_div _ _ p q, div_eq_iff (mul_ne_zero p q)]
    linear_combination (4 : ℝ) * root
  have c := kα_le (α := 0) (by norm_num) (by norm_num) x
  have d := kα_le (α := -1) le_rfl (by norm_num) x
  have e := kα_le (α := -(1 / 2)) (by norm_num) (by norm_num) x
  norm_num at c d e
  unfold lineKernel
  norm_num
  linarith

/-- The factor of the sign kernel after division by `cosh (x/2)`. -/
private theorem sign_factor (x : ℝ) : lineKernel (-1) x = 3 * (Real.cosh (x / 2) *
    (-(1 / 4) * (2 * Real.cosh x / (Real.cosh x ^ 2 - 1 / 2)) + 1 / 4 / Real.cosh x -
      3 / 8 / (Real.cosh x + 1) + 2 / 3 / (Real.cosh x + 1 / 2))) := by
  have h := kα_pair x
  have hu : 1 ≤ Real.cosh x := Real.one_le_cosh x
  have e0 : kα 0 x = Real.cosh (x / 2) / Real.cosh x := by rw [kα, sub_zero]
  have e1 : kα (-1) x = Real.cosh (x / 2) / (Real.cosh x + 1) := by rw [kα, sub_neg_eq_add]
  have e2 : kα (-(1 / 2)) x = Real.cosh (x / 2) / (Real.cosh x + 1 / 2) := by
    rw [kα, sub_neg_eq_add]
  rw [lineKernel, h, e0, e1, e2]
  ring

private theorem factor_le {u c : ℝ} (hu : 1 ≤ u)
    (h : (-(1 / 4) * (2 * u) * (u * (u + 1) * (u + 1 / 2)) +
      1 / 4 * ((u ^ 2 - 1 / 2) * (u + 1) * (u + 1 / 2)) -
      3 / 8 * ((u ^ 2 - 1 / 2) * u * (u + 1 / 2)) + 2 / 3 * ((u ^ 2 - 1 / 2) * u * (u + 1))) ≤
      c * ((u ^ 2 - 1 / 2) * u * (u + 1) * (u + 1 / 2))) :
    -(1 / 4) * (2 * u / (u ^ 2 - 1 / 2)) + 1 / 4 / u - 3 / 8 / (u + 1) + 2 / 3 / (u + 1 / 2) ≤ c := by
  have h1 : 0 < u ^ 2 - 1 / 2 := by nlinarith
  have h2 : 0 < u := by linarith
  have h3 : 0 < u + 1 := by linarith
  have h4 : 0 < u + 1 / 2 := by linarith
  rw [← div_le_iff₀ (by positivity)] at h
  refine le_trans (le_of_eq ?_) h
  have h5 : 2 * u ^ 2 - 1 ≠ 0 := by
    have : 0 < 2 * u ^ 2 - 1 := by linarith
    exact this.ne'
  field_simp

theorem signKernel_nonpos {x : ℝ} (h : Real.cosh x ≤ 2) : lineKernel (-1) x ≤ 0 := by
  have hu : 1 ≤ Real.cosh x := Real.one_le_cosh x
  have hf := factor_le (c := 0) hu (by
    set u := Real.cosh x
    nlinarith [mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 h),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 h)) (sub_nonneg.2 hu),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 h)) (sq_nonneg u)])
  rw [sign_factor]
  have := mul_nonpos_of_nonneg_of_nonpos (Real.cosh_pos (x / 2)).le hf
  linarith

theorem signKernel_le {x : ℝ} (h : Real.cosh x ≤ 6 / 5) : lineKernel (-1) x ≤ -(3 / 5) := by
  have hu : 1 ≤ Real.cosh x := Real.one_le_cosh x
  have hf := factor_le (c := -(1 / 5)) hu (by
    set u := Real.cosh x
    nlinarith [mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 h),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 h)) (sub_nonneg.2 hu),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 h)) (sq_nonneg u)])
  rw [sign_factor]
  have h1 : 1 ≤ Real.cosh (x / 2) := Real.one_le_cosh _
  nlinarith

/-! ### The caps -/

theorem continuous_kα {α : ℝ} (h : α < 1) : Continuous (kα α) :=
  (Real.continuous_cosh.comp (continuous_id.div_const 2)).div
    (Real.continuous_cosh.sub continuous_const)
    fun x => (sub_pos.2 (h.trans_le (Real.one_le_cosh x))).ne'

theorem continuous_lineKernel (s : ℝ) : Continuous (lineKernel s) := by
  have h0 := Real.sqrt_nonneg 2
  have a := continuous_kα root_lt
  have b := continuous_kα (by linarith : -(Real.sqrt 2 / 2) < 1)
  have c := continuous_kα (by norm_num : (0 : ℝ) < 1)
  have d := continuous_kα (by norm_num : (-1 : ℝ) < 1)
  have e := continuous_kα (by norm_num : (-(1 / 2) : ℝ) < 1)
  unfold lineKernel
  fun_prop

section Caps

-- The facts of `SigmaCapNumerics` for the spline, and `identity_bound`.
variable (f : ℝ → ℝ) (I : ℝ) (hc : Continuous f) (h0 : ∀ x, 0 ≤ f x)
  (hz : ∀ x, 6 / 5 ≤ |x| → f x = 0) (hhalf : (∫ x in (0 : ℝ)..(3 / 5), f x) = 11 / 24)
  (htotal : (∫ x in Ioi (0 : ℝ), f x) = 1 / 2) (hI : I < 35 / 36)
  (hcosh : Real.cosh (6 / 5) ≤ 2) (hcosh' : Real.cosh (3 / 5) ≤ 6 / 5)

include hc hz in
private theorem integrable_mul {g : ℝ → ℝ} (hg : Continuous g) : Integrable fun x => f x * g x := by
  refine (hc.mul hg).integrable_of_hasCompactSupport
    (HasCompactSupport.intro' (isCompact_Icc (a := -(6 / 5 : ℝ)) (b := 6 / 5)) isClosed_Icc ?_)
  intro x hx
  have : 6 / 5 ≤ |x| := le_of_not_ge fun h => hx (abs_le.1 h)
  simp [hz x this]

include hc h0 hz htotal hI in
/-- The degree-one cap of the trivial character is below `1 + (151/160)^4`: a constant and one more
orthonormal invariant eigenfunction at or below four do not fit. -/
theorem trivial_cap :
    1 / 3 * (I + ∫ x in Ioi (0 : ℝ), f x * lineKernel 1 x) < 1 + (151 / 160 : ℝ) ^ 4 := by
  have h : (∫ x in Ioi (0 : ℝ), f x * lineKernel 1 x) ≤ ∫ x in Ioi (0 : ℝ), f x * (289 / 48) :=
    setIntegral_mono (integrable_mul f hc hz (continuous_lineKernel 1)).integrableOn
      (integrable_mul f hc hz continuous_const).integrableOn
      fun x => mul_le_mul_of_nonneg_left (trivialKernel_le x) (h0 x)
  rw [integral_mul_const, htotal] at h
  norm_num at h ⊢
  linarith

include hc h0 hz hhalf hI hcosh hcosh' in
/-- The degree-three cap of the sign character is below the cap `911/1152` of the one-mode test. -/
theorem sign_cap : I + (∫ x in Ioi (0 : ℝ), f x * lineKernel (-1) x) < 911 / 1152 := by
  have hi := (integrable_mul f hc hz (continuous_lineKernel (-1))).integrableOn (s := Ioi (0 : ℝ))
  have hsplit : (∫ x in Ioi (0 : ℝ), f x * lineKernel (-1) x) =
      (∫ x in Ioc (0 : ℝ) (3 / 5), f x * lineKernel (-1) x) +
        ∫ x in Ioi (3 / 5 : ℝ), f x * lineKernel (-1) x := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi (by norm_num))),
      Ioc_union_Ioi_eq_Ioi (by norm_num)]
  have h1 : (∫ x in Ioc (0 : ℝ) (3 / 5), f x * lineKernel (-1) x) ≤
      ∫ x in Ioc (0 : ℝ) (3 / 5), f x * -(3 / 5) := by
    refine setIntegral_mono_on (hi.mono_set Ioc_subset_Ioi_self)
      (integrable_mul f hc hz continuous_const).integrableOn measurableSet_Ioc fun x hx => ?_
    refine mul_le_mul_of_nonneg_left (signKernel_le (le_trans ?_ hcosh')) (h0 x)
    exact Real.cosh_le_cosh.2 (by rw [abs_of_pos hx.1, abs_of_pos (by norm_num)]; exact hx.2)
  have h2 : (∫ x in Ioi (3 / 5 : ℝ), f x * lineKernel (-1) x) ≤ 0 := by
    refine setIntegral_nonpos measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := lt_trans (by norm_num : (0 : ℝ) < 3 / 5) hx
    rcases le_or_gt (6 / 5) x with h | h
    · simp [hz x (by rwa [abs_of_pos hx0])]
    · refine mul_nonpos_of_nonneg_of_nonpos (h0 x) (signKernel_nonpos (le_trans ?_ hcosh))
      exact Real.cosh_le_cosh.2 (by rw [abs_of_pos hx0, abs_of_pos (by norm_num)]; exact h.le)
  rw [intervalIntegral.integral_of_le (by norm_num)] at hhalf
  rw [integral_mul_const, hhalf] at h1
  rw [hsplit]
  linarith

end Caps

end Bolza.SpectralTrace.LineExclusion

#print axioms Bolza.SpectralTrace.LineExclusion.character_values
#print axioms Bolza.SpectralTrace.LineExclusion.sum_character
#print axioms Bolza.SpectralTrace.LineExclusion.trivialKernel_le
#print axioms Bolza.SpectralTrace.LineExclusion.signKernel_nonpos
#print axioms Bolza.SpectralTrace.LineExclusion.signKernel_le
#print axioms Bolza.SpectralTrace.LineExclusion.trivial_cap
#print axioms Bolza.SpectralTrace.LineExclusion.sign_cap
