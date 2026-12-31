/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.L2Space

/-! A rational calibration for the lower distortion bound: the pointwise inequality, the invariance of the one-form, and the last integral step.
The geodesic displacement is replaced by a rational field, so no exponential map and no Jacobi field occur. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.RationalCalibration

open Complex ComplexConjugate MeasureTheory

/-! ### Derivatives in `x`, `conj x`, `p`, `conj p` -/

/-- The real-linear map with the four Wirtinger coefficients. -/
def lin (a b c d : ℂ) : ℂ × ℂ →L[ℝ] ℂ :=
  a • ContinuousLinearMap.fst ℝ ℂ ℂ + b • (conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
    + c • ContinuousLinearMap.snd ℝ ℂ ℂ + d • (conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)

@[simp] theorem lin_apply (a b c d : ℂ) (v : ℂ × ℂ) :
    lin a b c d v = a * v.1 + b * conj v.1 + c * v.2 + d * conj v.2 := by simp [lin]

def Wirt (f : ℂ × ℂ → ℂ) (w : ℂ × ℂ) (a b c d : ℂ) : Prop := HasFDerivAt f (lin a b c d) w

namespace Wirt
variable {f g : ℂ × ℂ → ℂ} {w : ℂ × ℂ} {a b c d a' b' c' d' : ℂ}

theorem congr (h : Wirt f w a b c d) (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') : Wirt f w a' b' c' d' := by
  subst ha hb hc hd; exact h
theorem add (hf : Wirt f w a b c d) (hg : Wirt g w a' b' c' d') :
    Wirt (fun z => f z + g z) w (a + a') (b + b') (c + c') (d + d') :=
  (HasFDerivAt.add hf hg).congr_fderiv (by ext v <;> simp <;> ring)
theorem mul (hf : Wirt f w a b c d) (hg : Wirt g w a' b' c' d') :
    Wirt (fun z => f z * g z) w (f w * a' + g w * a) (f w * b' + g w * b) (f w * c' + g w * c) (f w * d' + g w * d) :=
  (HasFDerivAt.mul hf hg).congr_fderiv (by ext v <;> simp <;> ring)
theorem const (k : ℂ) : Wirt (fun _ => k) w 0 0 0 0 := (hasFDerivAt_const k w).congr_fderiv (by ext v <;> simp)
theorem comp {φ : ℂ → ℂ} {φ' : ℂ} (hφ : HasDerivAt φ φ' (f w)) (hf : Wirt f w a b c d) :
    Wirt (fun z => φ (f z)) w (φ' * a) (φ' * b) (φ' * c) (φ' * d) :=
  ((hφ.hasFDerivAt.restrictScalars ℝ).comp w hf).congr_fderiv (by ext v <;> simp <;> ring)
theorem inv (hf : Wirt f w a b c d) (h : f w ≠ 0) :
    Wirt (fun z => (f z)⁻¹) w (-(f w ^ 2)⁻¹ * a) (-(f w ^ 2)⁻¹ * b) (-(f w ^ 2)⁻¹ * c) (-(f w ^ 2)⁻¹ * d) :=
  comp (hasDerivAt_inv h) hf
theorem x : Wirt (fun z => z.1) w 1 0 0 0 := hasFDerivAt_fst.congr_fderiv (by ext v <;> simp)
theorem xb : Wirt (fun z => conj z.1) w 0 1 0 0 :=
  ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp w hasFDerivAt_fst).congr_fderiv (by ext v <;> simp)
theorem p : Wirt (fun z => z.2) w 0 0 1 0 := hasFDerivAt_snd.congr_fderiv (by ext v <;> simp)
theorem pb : Wirt (fun z => conj z.2) w 0 0 0 1 :=
  ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp w hasFDerivAt_snd).congr_fderiv (by ext v <;> simp)
end Wirt

/-! ### The one-form `Re (α dp + β dx)` -/

/-- `Im z` as a polynomial in `z` and `conj z`. -/
def ht (z : ℂ) : ℂ := -(I / 2) * (z + -1 * conj z)

theorem ht_eq (z : ℂ) : ht z = (z.im : ℂ) := by
  apply Complex.ext <;> (simp [ht]; try ring)

/-- `6 Im p Im x + |p - x|²`. -/
def den (z : ℂ × ℂ) : ℂ := 6 * (ht z.2 * ht z.1) + (z.2 + -1 * z.1) * (conj z.2 + -1 * conj z.1)

theorem den_eq (z : ℂ × ℂ) : den z = ((6 * (z.2.im * z.1.im) + normSq (z.2 - z.1) : ℝ) : ℂ) := by
  rw [den, ht_eq, ht_eq]; push_cast; rw [normSq_eq_conj_mul_self, map_sub]; ring

/-- The displacement `3 i P (p - x) (p - conj x) / (6 P X + |p - x|²)`. -/
def field (z : ℂ × ℂ) : ℂ := 3 * I * ht z.2 * ((z.2 + -1 * z.1) * (z.2 + -1 * conj z.1)) * (den z)⁻¹

def alpha (φ : ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  -3 * ((conj z.2 + -1 * conj z.1) * (conj z.2 + -1 * z.1)) * ((ht z.2)⁻¹ * (den z)⁻¹)
    + I * (φ z.2 * field z) + (2 * (ht z.2)⁻¹ + -4 * I * (z.2 + -1 * conj z.1)⁻¹)

def beta (z : ℂ × ℂ) : ℂ := -2 * (ht z.1)⁻¹ + -4 * I * (conj z.2 + -1 * z.1)⁻¹

/-- The term of `alpha` without `φ` is `-i conj V / P²`. -/
theorem alpha_eq (φ : ℂ → ℂ) (z : ℂ × ℂ) (hp : 0 < z.2.im) :
    alpha φ z = -I * (conj (field z) / ht z.2 ^ 2 - φ z.2 * field z) + (2 / ht z.2 - 4 * I / (z.2 - conj z.1)) := by
  have h : ht z.2 ≠ 0 := by rw [ht_eq]; exact_mod_cast hp.ne'
  have h1 : conj (ht z.2) = ht z.2 := by rw [ht_eq, conj_ofReal]
  have h2 : conj (den z) = den z := by rw [den_eq, conj_ofReal]
  have h3 : conj (field z) = -3 * I * ht z.2 * ((conj z.2 + -1 * conj z.1) * (conj z.2 + -1 * z.1)) * (den z)⁻¹ := by
    simp only [field, map_mul, map_inv₀, h1, h2, map_add, conj_I, conj_conj, map_neg, map_one, map_ofNat]; ring
  rw [h3, alpha, show z.2 - conj z.1 = z.2 + -1 * conj z.1 by ring]
  field_simp
  linear_combination (-3 * (conj z.2 - conj z.1) * (conj z.2 - z.1) * (den z)⁻¹) * I_sq

/-- The value of the exterior derivative of `Re (α dp + β dx)`, pulled back by a map with derivative `h ↦ A h + B conj h`, on the frame `1, i`. -/
def curl (L M : ℂ × ℂ →L[ℝ] ℂ) (A B : ℂ) : ℝ :=
  (L (1, A + B) * (I * (A - B)) - L (I, I * (A - B)) * (A + B) + (M (1, A + B) * I - M (I, I * (A - B)) * 1)).re

theorem curl_lin (a b c d a' b' c' d' A B : ℂ) :
    curl (lin a b c d) (lin a' b' c' d') A B =
      (2 * I * (b * A - a * B + d * (A * conj A - B * conj B) + b' + c' * B + d' * conj A)).re := by
  unfold curl; congr 1; simp only [lin_apply, map_add, map_sub, map_mul, map_one, conj_I]; ring

/-! ### The derivatives of `α` and `β` -/

/-! The three rational identities behind the derivatives. `y`, `q` stand for the conjugates of `x`, `p`. The left sides are the raw output of the rules of `Wirt`. -/

theorem coeff_x (x y p q P X N u φ' : ℂ) (hP : P ≠ 0) (hN : N ≠ 0) (hD : p + -1 * y ≠ 0)
    (hd : N = 6 * (P * X) + (p + -1 * x) * (q + -1 * y)) (hq : q = p - 2 * I * P) (hy : y = x - 2 * I * X) :
    ((((-3 * ((q + -1 * y) * (q + -1 * x))) * (P⁻¹ * (-(N ^ 2)⁻¹ * (-(3 * I * P) - (q - y))) + N⁻¹ * (-(P ^ 2)⁻¹ * 0)) + (P⁻¹ * N⁻¹) * (-3 * ((q + -1 * y) * (0 + (-1 * 1 + x * 0)) + (q + -1 * x) * (0 + (-1 * 0 + y * 0))) + ((q + -1 * y) * (q + -1 * x)) * 0)) + (I * (u * (((3 * I * P) * ((p + -1 * x) * (p + -1 * y))) * (-(N ^ 2)⁻¹ * (-(3 * I * P) - (q - y))) + N⁻¹ * ((3 * I * P) * ((p + -1 * x) * (0 + (-1 * 0 + y * 0)) + (p + -1 * y) * (0 + (-1 * 1 + x * 0))) + ((p + -1 * x) * (p + -1 * y)) * ((3 * I) * 0 + P * 0))) + ((3 * I * P) * ((p + -1 * x) * (p + -1 * y)) * N⁻¹) * (φ' * 0)) + (u * ((3 * I * P) * ((p + -1 * x) * (p + -1 * y)) * N⁻¹)) * 0)) + ((2 * (-(P ^ 2)⁻¹ * 0) + P⁻¹ * 0) + ((-4 * I) * (-((p + -1 * y) ^ 2)⁻¹ * (0 + (-1 * 0 + y * 0))) + ((p + -1 * y))⁻¹ * 0)))
      = -3 * I / N ^ 2 * ((q - y) ^ 2 + 3 * P ^ 2 * u * (p - y) ^ 2) := by
  field_simp
  subst hq hy
  rw [hd]
  ring_nf
  simp only [I_sq, I_pow_three, I_pow_four]
  ring

theorem coeff_xb (x y p q P X N u φ' : ℂ) (hP : P ≠ 0) (hN : N ≠ 0) (hD : p + -1 * y ≠ 0)
    (hd : N = 6 * (P * X) + (p + -1 * x) * (q + -1 * y)) (hq : q = p - 2 * I * P) (hy : y = x - 2 * I * X) :
    ((((-3 * ((q + -1 * y) * (q + -1 * x))) * (P⁻¹ * (-(N ^ 2)⁻¹ * (3 * I * P - (p - x))) + N⁻¹ * (-(P ^ 2)⁻¹ * 0)) + (P⁻¹ * N⁻¹) * (-3 * ((q + -1 * y) * (0 + (-1 * 0 + x * 0)) + (q + -1 * x) * (0 + (-1 * 1 + y * 0))) + ((q + -1 * y) * (q + -1 * x)) * 0)) + (I * (u * (((3 * I * P) * ((p + -1 * x) * (p + -1 * y))) * (-(N ^ 2)⁻¹ * (3 * I * P - (p - x))) + N⁻¹ * ((3 * I * P) * ((p + -1 * x) * (0 + (-1 * 1 + y * 0)) + (p + -1 * y) * (0 + (-1 * 0 + x * 0))) + ((p + -1 * x) * (p + -1 * y)) * ((3 * I) * 0 + P * 0))) + ((3 * I * P) * ((p + -1 * x) * (p + -1 * y)) * N⁻¹) * (φ' * 0)) + (u * ((3 * I * P) * ((p + -1 * x) * (p + -1 * y)) * N⁻¹)) * 0)) + ((2 * (-(P ^ 2)⁻¹ * 0) + P⁻¹ * 0) + ((-4 * I) * (-((p + -1 * y) ^ 2)⁻¹ * (0 + (-1 * 1 + y * 0))) + ((p + -1 * y))⁻¹ * 0)))
      = -4 * I / (p + -1 * y) ^ 2 + 3 * I / N ^ 2 * (3 * (q - x) ^ 2 + P ^ 2 * u * (p - x) ^ 2) := by
  field_simp
  subst hq hy
  rw [hd]
  ring_nf
  simp only [I_sq, I_pow_three, I_pow_four]
  ring

theorem coeff_pb (x y p q P X N u φ' : ℂ) (hP : P ≠ 0) (hN : N ≠ 0) (hD : p + -1 * y ≠ 0)
    (hd : N = 6 * (P * X) + (p + -1 * x) * (q + -1 * y)) (hq : q = p - 2 * I * P) (hy : y = x - 2 * I * X) :
    ((((-3 * ((q + -1 * y) * (q + -1 * x))) * (P⁻¹ * (-(N ^ 2)⁻¹ * (3 * I * X + (p - x))) + N⁻¹ * (-(P ^ 2)⁻¹ * (I / 2))) + (P⁻¹ * N⁻¹) * (-3 * ((q + -1 * y) * (1 + (-1 * 0 + x * 0)) + (q + -1 * x) * (1 + (-1 * 0 + y * 0))) + ((q + -1 * y) * (q + -1 * x)) * 0)) + (I * (u * (((3 * I * P) * ((p + -1 * x) * (p + -1 * y))) * (-(N ^ 2)⁻¹ * (3 * I * X + (p - x))) + N⁻¹ * ((3 * I * P) * ((p + -1 * x) * (0 + (-1 * 0 + y * 0)) + (p + -1 * y) * (0 + (-1 * 0 + x * 0))) + ((p + -1 * x) * (p + -1 * y)) * ((3 * I) * (I / 2) + P * 0))) + ((3 * I * P) * ((p + -1 * x) * (p + -1 * y)) * N⁻¹) * (φ' * 0)) + (u * ((3 * I * P) * ((p + -1 * x) * (p + -1 * y)) * N⁻¹)) * 0)) + ((2 * (-(P ^ 2)⁻¹ * (I / 2)) + P⁻¹ * 0) + ((-4 * I) * (-((p + -1 * y) ^ 2)⁻¹ * (0 + (-1 * 0 + y * 0))) + ((p + -1 * y))⁻¹ * 0)))
      = I / 2 / N ^ 2 * ((p - x) * (q - y) * ((p - x) * (q - y) + 12 * P * X) / P ^ 2 - 3 * u * ((p - x) * (p - y)) ^ 2) := by
  field_simp
  subst hq hy
  rw [hd]
  ring_nf
  simp only [I_sq, I_pow_three, I_pow_four, show I ^ 5 = I by rw [pow_succ, I_pow_four, one_mul]]
  ring

section Derivatives
variable {φ : ℂ → ℂ} {φ' : ℂ} {z : ℂ × ℂ}

theorem wirt_ht_fst : Wirt (fun z => ht z.1) z (-(I / 2)) (I / 2) 0 0 :=
  ((Wirt.const _).mul (Wirt.x.add ((Wirt.const _).mul Wirt.xb))).congr (by ring) (by ring) (by ring) (by ring)
theorem wirt_ht_snd : Wirt (fun z => ht z.2) z 0 0 (-(I / 2)) (I / 2) :=
  ((Wirt.const _).mul (Wirt.p.add ((Wirt.const _).mul Wirt.pb))).congr (by ring) (by ring) (by ring) (by ring)
theorem wirt_den : Wirt den z (-(3 * I * ht z.2) - (conj z.2 - conj z.1)) (3 * I * ht z.2 - (z.2 - z.1))
    (-(3 * I * ht z.1) + (conj z.2 - conj z.1)) (3 * I * ht z.1 + (z.2 - z.1)) :=
  (((Wirt.const _).mul (wirt_ht_snd.mul wirt_ht_fst)).add
    ((Wirt.p.add ((Wirt.const _).mul Wirt.x)).mul (Wirt.pb.add ((Wirt.const _).mul Wirt.xb)))).congr
    (by ring) (by ring) (by ring) (by ring)

theorem den_pos (hx : 0 < z.1.im) (hp : 0 < z.2.im) : 0 < 6 * (z.2.im * z.1.im) + normSq (z.2 - z.1) := by
  have := mul_pos hp hx; have := normSq_nonneg (z.2 - z.1); linarith

theorem sub_conj_ne (hx : 0 < z.1.im) (hp : 0 < z.2.im) : z.2 + -1 * conj z.1 ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this; linarith
theorem conj_sub_ne (hx : 0 < z.1.im) (hp : 0 < z.2.im) : conj z.2 + -1 * z.1 ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this; linarith

theorem wirt_beta (hx : 0 < z.1.im) (hp : 0 < z.2.im) :
    ∃ a, Wirt beta z a (I / ht z.1 ^ 2) 0 (4 * I / (conj z.2 + -1 * z.1) ^ 2) := by
  have h : ht z.1 ≠ 0 := by rw [ht_eq]; exact_mod_cast hx.ne'
  exact ⟨_, (((Wirt.const (-2)).mul (wirt_ht_fst.inv h)).add ((Wirt.const (-4 * I)).mul
    ((Wirt.pb.add ((Wirt.const (-1)).mul Wirt.x)).inv (conj_sub_ne hx hp)))).congr rfl (by ring) (by ring) (by ring)⟩

theorem wirt_alpha (hx : 0 < z.1.im) (hp : 0 < z.2.im) (hφ : HasDerivAt φ φ' z.2) :
    ∃ c, Wirt (alpha φ) z
      (-3 * I / den z ^ 2 * ((conj z.2 - conj z.1) ^ 2 + 3 * ht z.2 ^ 2 * φ z.2 * (z.2 - conj z.1) ^ 2))
      (-4 * I / (z.2 + -1 * conj z.1) ^ 2
        + 3 * I / den z ^ 2 * (3 * (conj z.2 - z.1) ^ 2 + ht z.2 ^ 2 * φ z.2 * (z.2 - z.1) ^ 2)) c
      (I / 2 / den z ^ 2 * ((z.2 - z.1) * (conj z.2 - conj z.1) * ((z.2 - z.1) * (conj z.2 - conj z.1) + 12 * ht z.2 * ht z.1)
        / ht z.2 ^ 2 - 3 * φ z.2 * ((z.2 - z.1) * (z.2 - conj z.1)) ^ 2)) := by
  have h : ht z.2 ≠ 0 := by rw [ht_eq]; exact_mod_cast hp.ne'
  have hN : den z ≠ 0 := by rw [den_eq]; exact_mod_cast (den_pos hx hp).ne'
  have h1 := sub_conj_ne hx hp
  have Wf : Wirt field z _ _ _ _ := ((Wirt.const (3 * I)).mul wirt_ht_snd).mul
    ((Wirt.p.add ((Wirt.const (-1)).mul Wirt.x)).mul (Wirt.p.add ((Wirt.const (-1)).mul Wirt.xb))) |>.mul (wirt_den.inv hN)
  have W := (((Wirt.const (-3)).mul ((Wirt.pb.add ((Wirt.const (-1)).mul Wirt.xb)).mul (Wirt.pb.add ((Wirt.const (-1)).mul Wirt.x)))).mul
    ((wirt_ht_snd.inv h).mul (wirt_den.inv hN))).add ((Wirt.const I).mul ((Wirt.comp hφ Wirt.p).mul Wf)) |>.add
    (((Wirt.const 2).mul (wirt_ht_snd.inv h)).add ((Wirt.const (-4 * I)).mul ((Wirt.p.add ((Wirt.const (-1)).mul Wirt.xb)).inv h1)))
  have hd : den z = 6 * (ht z.2 * ht z.1) + (z.2 + -1 * z.1) * (conj z.2 + -1 * conj z.1) := rfl
  have ep : conj z.2 = z.2 - 2 * I * ht z.2 := by simp only [ht]; linear_combination -(z.2 - conj z.2) * I_sq
  have ex : conj z.1 = z.1 - 2 * I * ht z.1 := by simp only [ht]; linear_combination -(z.1 - conj z.1) * I_sq
  refine ⟨_, W.congr ?_ ?_ rfl ?_⟩
  · exact coeff_x _ _ _ _ _ _ _ _ _ h hN h1 hd ep ex
  · exact coeff_xb _ _ _ _ _ _ _ _ _ h hN h1 hd ep ex
  · exact coeff_pb _ _ _ _ _ _ _ _ _ h hN h1 hd ep ex
end Derivatives

/-! ### The pointwise inequality -/

theorem re_sub_conj (k : ℂ) : (k - conj k).re = 0 := by simp

/-- **Exact value of the pulled-back exterior derivative.** `ν = P² conj φ(p)`, `c = A + ν conj B`, `d = B + ν conj A`. -/
theorem curl_eq {φ : ℂ → ℂ} {z : ℂ × ℂ} (hx : 0 < z.1.im) (hp : 0 < z.2.im) (hφ : DifferentiableAt ℂ φ z.2) (A B : ℂ) :
    2 + z.1.im ^ 2 * curl (fderiv ℝ (alpha φ) z) (fderiv ℝ beta z) A B =
      6 * z.1.im ^ 2 / (6 * (z.2.im * z.1.im) + normSq (z.2 - z.1)) ^ 2 *
        (-3 * (conj z.2 - z.1) ^ 2 * (A + z.2.im ^ 2 * conj (φ z.2) * conj B)
          - (conj z.2 - conj z.1) ^ 2 * (B + z.2.im ^ 2 * conj (φ z.2) * conj A)).re
      - (normSq A - normSq B) * z.1.im ^ 2 / z.2.im ^ 2 / (6 * (z.2.im * z.1.im) + normSq (z.2 - z.1)) ^ 2 *
        (normSq (z.2 - z.1) * (normSq (z.2 - z.1) + 12 * z.2.im * z.1.im)
          - 3 * (z.2.im ^ 2 * φ z.2 * ((z.2 - z.1) * (z.2 - conj z.1)) ^ 2).re) := by
  obtain ⟨c, ha⟩ := wirt_alpha hx hp hφ.hasDerivAt
  obtain ⟨a, hb⟩ := wirt_beta hx hp
  have h1 := sub_conj_ne hx hp
  have h2 := conj_sub_ne hx hp
  have hN := (den_pos hx hp).ne'
  rw [HasFDerivAt.fderiv ha, HasFDerivAt.fderiv hb, curl_lin, ht_eq, ht_eq, den_eq]
  obtain ⟨x, p⟩ := z
  simp only at *
  have hs : ((normSq (p - x) : ℝ) : ℂ) = (p - x) * (conj p - conj x) := by rw [normSq_eq_conj_mul_self, map_sub]; ring
  have hA : ((normSq A : ℝ) : ℂ) = A * conj A := (mul_conj A).symm
  have hB : ((normSq B : ℝ) : ℂ) = B * conj B := (mul_conj B).symm
  generalize hNr : 6 * (p.im * x.im) + normSq (p - x) = N at *
  generalize normSq (p - x) = s at *
  generalize normSq A = nA at *
  generalize normSq B = nB at *
  generalize φ p = u at *
  have hX := hx.ne'; have hP := hp.ne'
  generalize x.im = X at *
  generalize p.im = P at *
  have hX' : (X : ℂ) ≠ 0 := by exact_mod_cast hX
  have hP' : (P : ℂ) ≠ 0 := by exact_mod_cast hP
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  let k1 : ℂ := 8 * X ^ 2 * A / (p + -1 * conj x) ^ 2
  let k2 : ℂ := -6 * X ^ 2 / N ^ 2 * P ^ 2 * u * (p - x) ^ 2 * A
  let k3 : ℂ := -18 * X ^ 2 / N ^ 2 * P ^ 2 * u * (p - conj x) ^ 2 * B
  have e1 : conj k1 = 8 * X ^ 2 * conj A / (conj p + -1 * x) ^ 2 := by simp only [k1, map_mul, map_div₀, map_pow, map_add, map_sub, map_neg, map_one, map_ofNat, conj_ofReal, conj_conj]
  have e2 : conj k2 = -6 * X ^ 2 / N ^ 2 * P ^ 2 * conj u * (conj p - conj x) ^ 2 * conj A := by simp only [k2, map_mul, map_div₀, map_pow, map_add, map_sub, map_neg, map_one, map_ofNat, conj_ofReal, conj_conj]
  have e3 : conj k3 = -18 * X ^ 2 / N ^ 2 * P ^ 2 * conj u * (conj p - x) ^ 2 * conj B := by simp only [k3, map_mul, map_div₀, map_pow, map_add, map_sub, map_neg, map_one, map_ofNat, conj_ofReal, conj_conj]
  refine Eq.trans (b := (2 + (X : ℂ) ^ 2 * (2 * I * ((-4 * I / (p + -1 * conj x) ^ 2
        + 3 * I / N ^ 2 * (3 * (conj p - x) ^ 2 + P ^ 2 * u * (p - x) ^ 2)) * A
      - -3 * I / N ^ 2 * ((conj p - conj x) ^ 2 + 3 * P ^ 2 * u * (p - conj x) ^ 2) * B
      + I / 2 / N ^ 2 * ((p - x) * (conj p - conj x) * ((p - x) * (conj p - conj x) + 12 * P * X) / P ^ 2
        - 3 * u * ((p - x) * (p - conj x)) ^ 2) * (A * conj A - B * conj B)
      + I / X ^ 2 + 0 * B + 4 * I / (conj p + -1 * x) ^ 2 * conj A))).re) ?_ ?_
  · have h (w : ℂ) : (2 + (X : ℂ) ^ 2 * w).re = 2 + X ^ 2 * w.re := by rw [← ofReal_pow, add_re, re_ofReal_mul]; simp
    exact (h _).symm
  have key : (2 + (X : ℂ) ^ 2 * (2 * I * ((-4 * I / (p + -1 * conj x) ^ 2
        + 3 * I / N ^ 2 * (3 * (conj p - x) ^ 2 + P ^ 2 * u * (p - x) ^ 2)) * A
      - -3 * I / N ^ 2 * ((conj p - conj x) ^ 2 + 3 * P ^ 2 * u * (p - conj x) ^ 2) * B
      + I / 2 / N ^ 2 * ((p - x) * (conj p - conj x) * ((p - x) * (conj p - conj x) + 12 * P * X) / P ^ 2
        - 3 * u * ((p - x) * (p - conj x)) ^ 2) * (A * conj A - B * conj B)
      + I / X ^ 2 + 0 * B + 4 * I / (conj p + -1 * x) ^ 2 * conj A)))
      = ((6 * X ^ 2 / N ^ 2 : ℝ) : ℂ) * (-3 * (conj p - x) ^ 2 * (A + P ^ 2 * conj u * conj B)
          - (conj p - conj x) ^ 2 * (B + P ^ 2 * conj u * conj A))
        - (((nA - nB) * X ^ 2 / P ^ 2 / N ^ 2 : ℝ) : ℂ) * (((s * (s + 12 * P * X) : ℝ) : ℂ)
          - ((3 : ℝ) : ℂ) * (P ^ 2 * u * ((p - x) * (p - conj x)) ^ 2))
        + ((k1 - conj k1) + (k2 - conj k2) + (k3 - conj k3)) := by
    rw [e1, e2, e3]; push_cast; rw [hs, hA, hB]
    simp only [k1, k2, k3]
    generalize (p + -1 * conj x) = D1 at h1 ⊢
    generalize (conj p + -1 * x) = D2 at h2 ⊢
    have hXX : (X : ℂ) ^ 2 * ((X : ℂ) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hX')
    have hPP : (P : ℂ) ^ 2 * ((P : ℂ) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hP')
    linear_combination (2 * (X : ℂ) ^ 2 * ((-4 / D1 ^ 2 + 3 / N ^ 2 * (3 * (conj p - x) ^ 2 + P ^ 2 * u * (p - x) ^ 2)) * A
      + 3 / N ^ 2 * ((conj p - conj x) ^ 2 + 3 * P ^ 2 * u * (p - conj x) ^ 2) * B
      + 1 / 2 / N ^ 2 * ((p - x) * (conj p - conj x) * ((p - x) * (conj p - conj x) + 12 * P * X) / P ^ 2
        - 3 * u * ((p - x) * (p - conj x)) ^ 2) * (A * conj A - B * conj B) + 1 / X ^ 2 + 4 / D2 ^ 2 * conj A)) * I_sq
      - 2 * hXX - 3 * (A * conj A - B * conj B) * X ^ 2 / N ^ 2 * u * ((p - x) * (p - conj x)) ^ 2 * hPP
  rw [key]
  simp only [add_re, sub_re, re_ofReal_mul, ofReal_re, conj_re]
  ring

/-- **The pointwise inequality.** `φ` is holomorphic and `|ν| ≤ 1/3`. No bound for the distance of `x` and `p` is necessary. -/
theorem two_add_curl_le {φ : ℂ → ℂ} {z : ℂ × ℂ} (hx : 0 < z.1.im) (hp : 0 < z.2.im) (hφ : DifferentiableAt ℂ φ z.2)
    (hν : z.2.im ^ 2 * ‖φ z.2‖ ≤ 1 / 3) {A B : ℂ}
    (hJ : ‖B‖ ≤ ‖A‖) :
    2 + z.1.im ^ 2 * curl (fderiv ℝ (alpha φ) z) (fderiv ℝ beta z) A B ≤
      2 * (z.1.im / z.2.im) * ‖A + z.2.im ^ 2 * conj (φ z.2) * conj B‖ := by
  rw [curl_eq hx hp hφ]
  have hN := den_pos hx hp
  obtain ⟨x, p⟩ := z
  simp only at *
  set ν : ℂ := (p.im : ℂ) ^ 2 * conj (φ p) with hνd
  have hνn : ‖ν‖ ≤ 1 / 3 := by simpa [hνd, abs_of_pos hp] using hν
  have hs0 := normSq_nonneg (p - x)
  have hq : normSq (p - conj x) = normSq (p - x) + 4 * p.im * x.im := by simp [normSq_apply]; ring
  have n1 : ‖conj p - x‖ ^ 2 = normSq (p - x) + 4 * p.im * x.im := by
    rw [← hq, normSq_eq_norm_sq, ← norm_conj]; simp
  have n2 : ‖conj p - conj x‖ ^ 2 = normSq (p - x) := by rw [normSq_eq_norm_sq, ← map_sub, norm_conj]
  -- `|d| ≤ |c|`
  have hdc : ‖B + ν * conj A‖ ≤ ‖A + ν * conj B‖ := by
    have e : normSq (A + ν * conj B) - normSq (B + ν * conj A) = (1 - normSq ν) * (normSq A - normSq B) := by
      simp [normSq_apply]; ring
    have h1 : normSq ν ≤ 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg ν]
    have h2 : normSq B ≤ normSq A := by rw [normSq_eq_norm_sq, normSq_eq_norm_sq]; gcongr
    have h3 : 0 ≤ (1 - normSq ν) * (normSq A - normSq B) := mul_nonneg (by linarith) (by linarith)
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq (B + _)] at e
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
  -- the Jacobian term has a sign
  have hex : 0 ≤ normSq (p - x) * (normSq (p - x) + 12 * p.im * x.im)
      - 3 * ((p.im : ℂ) ^ 2 * φ p * ((p - x) * (p - conj x)) ^ 2).re := by
    have h1 := re_le_norm ((p.im : ℂ) ^ 2 * φ p * ((p - x) * (p - conj x)) ^ 2)
    have h2 : ‖(p.im : ℂ) ^ 2 * φ p * ((p - x) * (p - conj x)) ^ 2‖ = ‖ν‖ * (normSq (p - x) * (normSq (p - x) + 4 * p.im * x.im)) := by
      rw [← hq, normSq_eq_norm_sq, normSq_eq_norm_sq, hνd]; simp only [norm_mul, norm_pow, RCLike.norm_conj]; ring
    have h3 : 0 ≤ normSq (p - x) * (normSq (p - x) + 4 * p.im * x.im) := by positivity
    have h4 := mul_le_mul_of_nonneg_right hνn h3
    have h5 : 0 ≤ normSq (p - x) * (p.im * x.im) := by positivity
    rw [h2] at h1; nlinarith
  have hJ' : 0 ≤ normSq A - normSq B := by rw [normSq_eq_norm_sq, normSq_eq_norm_sq]; have : ‖B‖ ^ 2 ≤ ‖A‖ ^ 2 := by gcongr
                                           linarith
  have hre : (-3 * (conj p - x) ^ 2 * (A + ν * conj B) - (conj p - conj x) ^ 2 * (B + ν * conj A)).re
      ≤ (4 * normSq (p - x) + 12 * (p.im * x.im)) * ‖A + ν * conj B‖ := by
    refine (re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
    simp only [norm_mul, norm_pow, norm_neg, n1, n2]
    have := mul_le_mul_of_nonneg_left hdc hs0
    norm_num; nlinarith
  generalize normSq (p - x) = s at *
  generalize ‖A + ν * conj B‖ = C at *
  have hC : 0 ≤ C := (norm_nonneg _).trans hdc
  have t1 : 0 ≤ (normSq A - normSq B) * x.im ^ 2 / p.im ^ 2 / (6 * (p.im * x.im) + s) ^ 2 *
      (s * (s + 12 * p.im * x.im) - 3 * ((p.im : ℂ) ^ 2 * φ p * ((p - x) * (p - conj x)) ^ 2).re) := by positivity
  have t2 : 6 * x.im ^ 2 / (6 * (p.im * x.im) + s) ^ 2 * ((4 * s + 12 * (p.im * x.im)) * C) ≤ 2 * (x.im / p.im) * C := by
    rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ hC
    rw [← sub_nonneg]
    have : 2 * (x.im / p.im) - 6 * x.im ^ 2 / (6 * (p.im * x.im) + s) ^ 2 * (4 * s + 12 * (p.im * x.im))
        = 2 * x.im * s ^ 2 / (p.im * (6 * (p.im * x.im) + s) ^ 2) := by field_simp; ring
    rw [this]; positivity
  have t3 := mul_le_mul_of_nonneg_left hre (show 0 ≤ 6 * x.im ^ 2 / (6 * (p.im * x.im) + s) ^ 2 by positivity)
  linarith

/-! ### The meaning of `curl` -/

/-- For a map with a differentiable derivative, `curl` is the exterior derivative of the pulled-back form `Re (L(x, G x) dG + M(x, G x) dx)`. -/
theorem curl_eq_pullback {L M : ℂ × ℂ → ℂ} {G : ℂ → ℂ} {x : ℂ} (hG : ContDiffAt ℝ 2 G x)
    (hL : DifferentiableAt ℝ L (x, G x)) (hM : DifferentiableAt ℝ M (x, G x)) {A B : ℂ}
    (h1 : fderiv ℝ G x 1 = A + B) (h2 : fderiv ℝ G x I = I * (A - B)) :
    fderiv ℝ (fun y => (L (y, G y) * fderiv ℝ G y I + M (y, G y) * I).re) x 1
      - fderiv ℝ (fun y => (L (y, G y) * fderiv ℝ G y 1 + M (y, G y) * 1).re) x I
      = curl (fderiv ℝ L (x, G x)) (fderiv ℝ M (x, G x)) A B := by
  have hG1 : DifferentiableAt ℝ G x := hG.differentiableAt (by norm_num)
  have hG2 : DifferentiableAt ℝ (fderiv ℝ G) x := (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hs : fderiv ℝ (fderiv ℝ G) x 1 I = fderiv ℝ (fderiv ℝ G) x I 1 :=
    (hG.isSymmSndFDerivAt (by simp)).eq 1 I
  have hj : HasFDerivAt (fun y => (y, G y)) ((ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ G x)) x :=
    (hasFDerivAt_id x).prodMk hG1.hasFDerivAt
  have key (v w : ℂ) : fderiv ℝ (fun y => (L (y, G y) * fderiv ℝ G y v + M (y, G y) * v).re) x w =
      (L (x, G x) * fderiv ℝ (fderiv ℝ G) x w v + fderiv ℝ L (x, G x) (w, fderiv ℝ G x w) * fderiv ℝ G x v
        + fderiv ℝ M (x, G x) (w, fderiv ℝ G x w) * v).re := by
    have a := (hL.hasFDerivAt.comp x hj).mul (hG2.hasFDerivAt.clm_apply (hasFDerivAt_const v x))
    have b := (hM.hasFDerivAt.comp x hj).mul (hasFDerivAt_const v x)
    have c := reCLM.hasFDerivAt.comp x (a.add b)
    rw [show (fun y => (L (y, G y) * fderiv ℝ G y v + M (y, G y) * v).re) = _ from rfl]
    refine (congrArg (fun T : ℂ →L[ℝ] ℝ => T w) (HasFDerivAt.fderiv c)).trans ?_
    simp; ring
  rw [key, key, hs, h1, h2, curl, ← sub_re]
  congr 1; ring

/-! ### Invariance under the diagonal action -/

section Invariance
variable {a b c d : ℝ} {φ : ℂ → ℂ} {x p : ℂ}

theorem denom_ne (hdet : a * d - b * c = 1) (hx : 0 < x.im) : (c : ℂ) * x + d ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h; have h2 := congrArg Complex.re h
  simp at h1 h2
  rcases h1 with h1 | h1
  · rw [h1] at h2 hdet; simp at h2; rw [h2] at hdet; simp at hdet
  · exact hx.ne' h1

set_option maxHeartbeats 1000000 in
/-- `α` has weight two in `p` and `β` has weight two in `x`. Thus `Re (α dp + β dx)` is invariant when `φ` is a quadratic differential. -/
theorem invariant (hdet : a * d - b * c = 1) (hx : 0 < x.im) (hp : 0 < p.im)
    (hφ : φ ((a * p + b) / (c * p + d)) = (c * p + d) ^ 4 * φ p) :
    alpha φ ((a * x + b) / (c * x + d), (a * p + b) / (c * p + d)) = (c * p + d) ^ 2 * alpha φ (x, p) ∧
      beta ((a * x + b) / (c * x + d), (a * p + b) / (c * p + d)) = (c * x + d) ^ 2 * beta (x, p) := by
  have jx := denom_ne (a := a) (b := b) hdet hx
  have jp := denom_ne (a := a) (b := b) hdet hp
  have jy : (c : ℂ) * conj x + d ≠ 0 := by simpa using (map_ne_zero (starRingEnd ℂ)).2 jx
  have jq : (c : ℂ) * conj p + d ≠ 0 := by simpa using (map_ne_zero (starRingEnd ℂ)).2 jp
  have hdet' : (a : ℂ) * d - b * c = 1 := by exact_mod_cast hdet
  have hP : ht p ≠ 0 := by rw [ht_eq]; exact_mod_cast hp.ne'
  have hX : ht x ≠ 0 := by rw [ht_eq]; exact_mod_cast hx.ne'
  have hN : den (x, p) ≠ 0 := by rw [den_eq]; exact_mod_cast (den_pos (z := (x, p)) hx hp).ne'
  have D1 := sub_conj_ne (z := (x, p)) hx hp
  have D2 := conj_sub_ne (z := (x, p)) hx hp
  have cx : conj ((a * x + b) / (c * x + d)) = (a * conj x + b) / (c * conj x + d) := by simp
  have cp : conj ((a * p + b) / (c * p + d)) = (a * conj p + b) / (c * conj p + d) := by simp
  have dif (u v : ℂ) (hu : (c : ℂ) * u + d ≠ 0) (hv : (c : ℂ) * v + d ≠ 0) :
      (a * u + b) / (c * u + d) + -1 * ((a * v + b) / (c * v + d)) = (u + -1 * v) / ((c * u + d) * (c * v + d)) := by
    have h (m n U V : ℂ) (hU : U ≠ 0) (hV : V ≠ 0) : m / U + -1 * (n / V) = (m * V - n * U) / (U * V) := by field_simp; ring
    rw [h _ _ _ _ hu hv]; congr 1; linear_combination (u - v) * hdet'
  have hP' : ht ((a * p + b) / (c * p + d)) = ht p / ((c * p + d) * (c * conj p + d)) := by
    rw [ht, cp, dif _ _ jp jq, ht]; ring
  have hX' : ht ((a * x + b) / (c * x + d)) = ht x / ((c * x + d) * (c * conj x + d)) := by
    rw [ht, cx, dif _ _ jx jy, ht]; ring
  have hN' : den ((a * x + b) / (c * x + d), (a * p + b) / (c * p + d)) =
      den (x, p) / ((c * x + d) * (c * conj x + d) * ((c * p + d) * (c * conj p + d))) := by
    simp only [den]; rw [hP', hX', cx, cp, dif _ _ jp jx, dif _ _ jq jy]; field_simp
  have ep : conj p = p - 2 * I * ht p := by simp only [ht]; linear_combination -(p - conj p) * I_sq
  have ex : conj x = x - 2 * I * ht x := by simp only [ht]; linear_combination -(x - conj x) * I_sq
  have eq : (c : ℂ) * conj p + d = (c * p + d) - 2 * I * c * ht p := by rw [ep]; ring
  have ey : (c : ℂ) * conj x + d = (c * x + d) - 2 * I * c * ht x := by rw [ex]; ring
  have ey' : (c : ℂ) * conj x + d = (c * p + d) - c * (p + -1 * conj x) := by ring
  have eq' : (c : ℂ) * conj p + d = (c * x + d) + c * (conj p + -1 * x) := by ring
  constructor
  · have br : 2 * (ht p / ((c * p + d) * (c * conj p + d)))⁻¹ + -4 * I * ((p + -1 * conj x) / ((c * p + d) * (c * conj x + d)))⁻¹
        = (c * p + d) ^ 2 * (2 * (ht p)⁻¹ + -4 * I * (p + -1 * conj x)⁻¹) := by
      rw [eq, ey']
      simp only at D1
      generalize (p + -1 * conj x) = D at *
      generalize (c : ℂ) * p + d = U at *
      field_simp; ring
    simp only [alpha, field, hφ, cx, cp, hP', hN', dif _ _ jp jx, dif _ _ jp jy, dif _ _ jq jy, dif _ _ jq jx, br]
    rw [mul_add _ _ (2 * (ht p)⁻¹ + _)]
    refine congrArg (fun t : ℂ =>
      t + (c * p + d) ^ 2 * (2 * (ht p)⁻¹ + -4 * I * (p + -1 * conj x)⁻¹)) ?_
    clear br eq ey ey' eq' hN' hP' hX' ep ex dif cx cp
    generalize den (x, p) = N at *
    generalize (c : ℂ) * p + d = U at *
    generalize (c : ℂ) * x + d = V at *
    generalize (c : ℂ) * conj p + d = U' at *
    generalize (c : ℂ) * conj x + d = V' at *
    field_simp
  · simp only [beta, cp, hX', dif _ _ jq jx]
    rw [ey, eq']
    simp only at D2
    generalize (conj p + -1 * x) = D at *
    generalize (c : ℂ) * x + d = U at *
    field_simp; ring
end Invariance

/-! ### The integral step -/

/-- The chain rule for `f = g ∘ G`: `f` has the Beltrami modulus `m`, `g` has the coefficient `ν`. -/
theorem normSq_chain {ν A B : ℂ} {m : ℝ} (hm0 : 0 ≤ m) (hm : m < 1) (h : ‖B + ν * conj A‖ = m * ‖A + ν * conj B‖) :
    ‖A + ν * conj B‖ ^ 2 = (normSq A - normSq B) * (1 - ‖ν‖ ^ 2) * (1 + m ^ 2 / (1 - m ^ 2)) := by
  have e : normSq (A + ν * conj B) - normSq (B + ν * conj A) = (1 - normSq ν) * (normSq A - normSq B) := by
    simp [normSq_apply]; ring
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq (B + _), normSq_eq_norm_sq ν, h] at e
  have : 1 - m ^ 2 ≠ 0 := by nlinarith
  field_simp; linear_combination e

/-- **The integral step.** `m` is the hyperbolic area of the source surface, with total mass `a`. `K` is the exterior derivative of the
pulled-back form, `C` is `(X / P) |c|`, `Q` is the hyperbolic Jacobian times `1 - |ν|²`, and `D = |μ|² / (1 - |μ|²)`. -/
theorem normSq_le {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} [IsFiniteMeasure m] {K C Q D : Ω → ℝ} {a S E : ℝ}
    (ha : 0 < a) (hm : m.real Set.univ = a) (hK : Integrable K m) (hK0 : ∫ w, K w ∂m = 0)
    (hpt : ∀ᵐ w ∂m, 2 + K w ≤ 2 * C w) (hC : ∀ᵐ w ∂m, C w ^ 2 = Q w * (1 + D w))
    (hQ : Integrable Q m) (hQS : ∫ w, Q w ∂m ≤ a - S)
    (hD : Integrable D m) (hD0 : ∀ᵐ w ∂m, 0 ≤ D w) (hDE : ∫ w, D w ∂m = E) :
    S ≤ a * E / (a + E) ∧ S ≤ E := by
  have hE : 0 ≤ E := hDE ▸ integral_nonneg_of_ae hD0
  have hk : 0 < a + E := by linarith
  have hle : ∀ᵐ w ∂m, 2 + K w ≤ (a + E) / a * Q w + a / (a + E) * (1 + D w) := by
    filter_upwards [hpt, hC, hD0] with w h1 h2 h3
    refine h1.trans ?_
    have h4 : 0 < 1 + D w := by linarith
    have h5 : Q w = C w ^ 2 / (1 + D w) := by field_simp; linarith
    have h6 : (a + E) / a * Q w + a / (a + E) * (1 + D w) - 2 * C w
        = ((a + E) * C w - a * (1 + D w)) ^ 2 / (a * (a + E) * (1 + D w)) := by rw [h5]; field_simp; ring
    have h7 : 0 ≤ ((a + E) * C w - a * (1 + D w)) ^ 2 / (a * (a + E) * (1 + D w)) := by positivity
    linarith
  have h1D : Integrable (fun w => 1 + D w) m := (integrable_const 1).add hD
  have hi := integral_mono_ae ((integrable_const 2).add hK) ((hQ.const_mul _).add (h1D.const_mul _)) hle
  simp only [Pi.add_apply] at hi
  rw [integral_add (integrable_const 2) hK, integral_add (hQ.const_mul _) (h1D.const_mul _), integral_const_mul, integral_const_mul,
    integral_add (integrable_const 1) hD, integral_const, integral_const, hm, hK0, hDE] at hi
  simp only [smul_eq_mul, mul_one, add_zero] at hi
  have h2 : (a + E) / a * ∫ w, Q w ∂m ≤ (a + E) / a * (a - S) := mul_le_mul_of_nonneg_left hQS (by positivity)
  have h3 : a / (a + E) * (a + E) = a := by field_simp
  have h4 : a ≤ (a + E) / a * (a - S) := by linarith
  have h5 : a * a ≤ (a + E) * (a - S) := by
    have := mul_le_mul_of_nonneg_right h4 ha.le
    rwa [show (a + E) / a * (a - S) * a = (a + E) * (a - S) by field_simp] at this
  have h6 : S ≤ a * E / (a + E) := by rw [le_div_iff₀ hk]; linarith
  refine ⟨h6, h6.trans ?_⟩
  rw [div_le_iff₀ hk]; nlinarith

end Bolza.PaperSkeleton.IntegratedChart.RationalCalibration

#print axioms Bolza.PaperSkeleton.IntegratedChart.RationalCalibration.alpha_eq
#print axioms Bolza.PaperSkeleton.IntegratedChart.RationalCalibration.wirt_alpha
#print axioms Bolza.PaperSkeleton.IntegratedChart.RationalCalibration.wirt_beta
#print axioms Bolza.PaperSkeleton.IntegratedChart.RationalCalibration.curl_eq
#print axioms Bolza.PaperSkeleton.IntegratedChart.RationalCalibration.two_add_curl_le
#print axioms Bolza.PaperSkeleton.IntegratedChart.RationalCalibration.curl_eq_pullback
#print axioms Bolza.PaperSkeleton.IntegratedChart.RationalCalibration.invariant
#print axioms Bolza.PaperSkeleton.IntegratedChart.RationalCalibration.normSq_chain
#print axioms Bolza.PaperSkeleton.IntegratedChart.RationalCalibration.normSq_le
