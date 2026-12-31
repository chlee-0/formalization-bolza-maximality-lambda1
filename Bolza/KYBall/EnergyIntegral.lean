/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.BeltramiBounds
import Bolza.GradientForm

noncomputable section

namespace Bolza.KYBall.EnergyIntegral

open MeasureTheory
open scoped BigOperators ComplexConjugate

abbrev Weight := Matrix (Fin 3) (Fin 3) ℝ

/-- Complex representation of a real gradient in the selected orthonormal coframe.
The argument is the Wirtinger coefficient, which is half the gradient. -/
def base (a b : ℂ) : ℝ := 4 * (a * conj b).re

def act (ν a : ℂ) : ℂ := -conj (ν * a)

def lin (ν a b : ℂ) : ℝ := -4 * (ν * a * b).re

def plus (ν a b : ℂ) : ℝ := base a b + lin ν a b

def inv (ν a b : ℂ) : ℝ := plus ν a b / (1 - ‖ν‖ ^ 2)

def deform (ν a b : ℂ) : ℝ := 2 * inv ν a b - base a b

def coords (a : ℂ) : Fin 2 → ℝ := ![2 * a.re, -2 * a.im]

theorem base_self (a : ℂ) : base a a = 4 * ‖a‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [base, Complex.mul_re]
  <;> ring

theorem lin_self_bound (ν a : ℂ) : |lin ν a a| ≤ ‖ν‖ * base a a := by
  rw [lin, abs_mul, base_self, show |(-4 : ℝ)| = 4 by norm_num, mul_left_comm ‖ν‖ 4]
  exact mul_le_mul_of_nonneg_left (NonlinearEnergy.product_re_bound ν a) (by norm_num)

theorem deform_self (ν a : ℂ) (hν : ‖ν‖ < 1) :
    deform ν a a = NonlinearEnergy.density ν a := by
  rw [deform, inv, plus, base_self, lin, NonlinearEnergy.density, NonlinearEnergy.norm_square]
  field_simp [(BeltramiMatrix.det_pos ν hν).ne']
  <;> ring

theorem transformed_pair (ν a b : ℂ) (hν : ‖ν‖ < 1) :
    base ((conj a - ν * a) / (Real.sqrt (1 - ‖ν‖ ^ 2) : ℂ))
      ((conj b - ν * b) / (Real.sqrt (1 - ‖ν‖ ^ 2) : ℂ)) = deform ν a b := by
  have hd := BeltramiMatrix.det_pos ν hν
  let d : ℝ := Real.sqrt (1 - ‖ν‖ ^ 2)
  have hd2 : d ^ 2 = 1 - ‖ν‖ ^ 2 := Real.sq_sqrt hd.le
  have hdc : ((d : ℂ) * (d : ℂ)) = ((1 - ‖ν‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← pow_two, hd2]
  change base ((conj a - ν * a) / (d : ℂ)) ((conj b - ν * b) / (d : ℂ)) = _
  rw [base, map_div₀, Complex.conj_ofReal, div_mul_div_comm, hdc, Complex.div_ofReal_re]
  unfold deform inv plus base lin
  generalize hden : 1 - ‖ν‖ ^ 2 = denominator at hd ⊢
  simp only [map_sub, map_mul, Complex.conj_conj, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  field_simp [hd.ne']
  rw [← hden, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- Pointwise expansion of the deformed pairing in KY, before integrating the cross terms. -/
theorem substitution (ν a b u v : ℂ) (hν : ‖ν‖ < 1) :
    deform ν (a + u) (b + v) =
      base a b + 2 * lin ν a b + base a v + base u b - base u v +
        2 * inv ν (u + act ν a) (v + act ν b) := by
  unfold deform inv plus base lin act
  have hd := (BeltramiMatrix.det_pos ν hν).ne'
  generalize hden : 1 - ‖ν‖ ^ 2 = denominator at hd ⊢
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im]
  field_simp [hd]
  rw [← hden, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- Pointwise expansion of the ordinary norm of the corrected gradient. -/
theorem corrected_pair (ν a b u v : ℂ) :
    base (u + act ν a) (v + act ν b) =
      base u v + lin ν a v + lin ν u b + ‖ν‖ ^ 2 * base a b := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [base, act, lin, Complex.mul_re, Complex.mul_im]
  <;> ring

/-- The cubic expansion of the linear term in KY. -/
theorem cubic_pair (ν a u : ℂ) :
    lin ν (u + act ν a) (u + act ν a) =
      lin ν u u + 2 * (‖ν‖ ^ 2 * base a u) + ‖ν‖ ^ 2 * lin ν a a := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [base, act, lin, Complex.mul_re, Complex.mul_im]
  <;> ring

section Measure

variable {Ω : Type*} [MeasurableSpace Ω]

def pairAt (W : Weight) (B : ℂ → ℂ → ℝ) (a b : Fin 3 → ℂ) : ℝ :=
  ∑ i, ∑ j, W i j * B (a i) (b j)

def pairing (vol : Measure Ω) (W : Weight) (B : Ω → ℂ → ℂ → ℝ)
    (a b : Fin 3 → Ω → ℂ) : ℝ :=
  ∑ i, ∑ j, W i j * ∫ p, B p (a i p) (b j p) ∂vol

theorem pairing_integral (vol : Measure Ω) (W : Weight) (B : Ω → ℂ → ℂ → ℝ)
    (a b : Fin 3 → Ω → ℂ) (h : ∀ i j, Integrable (fun p => B p (a i p) (b j p)) vol) :
    pairing vol W B a b = ∫ p, pairAt W (B p) (fun i => a i p) (fun i => b i p) ∂vol := by
  unfold pairAt pairing
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    · intro j _
      exact (h i j).const_mul _
  · intro i _
    exact integrable_finsetSum _ (fun j _ => (h i j).const_mul _)

theorem base_integrable {vol : Measure Ω} {a b : Ω → ℂ}
    (ha : MemLp a 2 vol) (hb : MemLp b 2 vol) :
    Integrable (fun p => base (a p) (b p)) vol := by
  have hbc : MemLp (fun p => conj (b p)) 2 vol := by
    refine hb.mono (Complex.continuous_conj.comp_aestronglyMeasurable
      hb.aestronglyMeasurable) ?_
    exact ae_of_all _ fun p => by rw [Complex.norm_conj]
  have hi := Complex.reCLM.integrable_comp (ha.integrable_mul hbc)
  simpa only [base, Function.comp_apply, Complex.reCLM_apply, Pi.mul_apply] using hi.const_mul 4

theorem lin_integrable {vol : Measure Ω} {ν a b : Ω → ℂ} {k : ℝ}
    (hν : AEStronglyMeasurable ν vol) (hk : ∀ᵐ p ∂vol, ‖ν p‖ ≤ k)
    (ha : MemLp a 2 vol) (hb : MemLp b 2 vol) :
    Integrable (fun p => lin (ν p) (a p) (b p)) vol :=
  (GradientForm.variation_integrable hν hk ha hb).const_mul (-4)

theorem integral_substitution {vol : Measure Ω} {ν a b u v : Ω → ℂ}
    (hν : ∀ᵐ p ∂vol, ‖ν p‖ < 1)
    (h₁ : Integrable (fun p => base (a p) (b p)) vol)
    (h₂ : Integrable (fun p => lin (ν p) (a p) (b p)) vol)
    (h₃ : Integrable (fun p => base (a p) (v p)) vol)
    (h₄ : Integrable (fun p => base (u p) (b p)) vol)
    (h₅ : Integrable (fun p => base (u p) (v p)) vol)
    (h₆ : Integrable (fun p => inv (ν p) (u p + act (ν p) (a p))
      (v p + act (ν p) (b p))) vol) :
    (∫ p, deform (ν p) (a p + u p) (b p + v p) ∂vol) =
      (∫ p, base (a p) (b p) ∂vol) + 2 * (∫ p, lin (ν p) (a p) (b p) ∂vol) +
      (∫ p, base (a p) (v p) ∂vol) + (∫ p, base (u p) (b p) ∂vol) -
      (∫ p, base (u p) (v p) ∂vol) +
      2 * (∫ p, inv (ν p) (u p + act (ν p) (a p)) (v p + act (ν p) (b p)) ∂vol) := by
  refine (integral_congr_ae (hν.mono fun p hp =>
    substitution (ν p) (a p) (b p) (u p) (v p) hp)).trans ?_
  have h12 : Integrable (fun p => base (a p) (b p) + 2 * lin (ν p) (a p) (b p)) vol :=
    h₁.add (h₂.const_mul 2)
  have h123 : Integrable (fun p =>
      base (a p) (b p) + 2 * lin (ν p) (a p) (b p) + base (a p) (v p)) vol := h12.add h₃
  have h1234 : Integrable (fun p =>
      base (a p) (b p) + 2 * lin (ν p) (a p) (b p) + base (a p) (v p) +
      base (u p) (b p)) vol := h123.add h₄
  have h12345 : Integrable (fun p =>
      base (a p) (b p) + 2 * lin (ν p) (a p) (b p) + base (a p) (v p) +
      base (u p) (b p) - base (u p) (v p)) vol := h1234.sub h₅
  rw [integral_add h12345 (h₆.const_mul 2), integral_sub h1234 h₅,
    integral_add h123 h₄, integral_add h12 h₃, integral_add h₁ (h₂.const_mul 2)]
  simp only [integral_const_mul]

end Measure

end Bolza.KYBall.EnergyIntegral
