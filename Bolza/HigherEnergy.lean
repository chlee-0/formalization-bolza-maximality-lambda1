/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.FullResolvent

@[expose] public section
noncomputable section
namespace Bolza.HigherEnergy
open Complex MeasureTheory
open scoped ENNReal ComplexConjugate
variable {X V : Type*} [MeasurableSpace X] [AddCommGroup V] [Module ℝ V]

/-- Multiplication by the modulus, not by the Beltrami coefficient itself. -/
def weighted (d : V →ₗ[ℝ] (X → ℂ)) (mu : X → ℂ) : V →ₗ[ℝ] (X → ℂ) where
  toFun u x := (‖mu x‖ : ℂ) * d u x
  map_add' u v := by ext x; simp [mul_add]
  map_smul' r u := by ext x; simp [Complex.real_smul, mul_left_comm]

theorem weighted_norm (d : V →ₗ[ℝ] (X → ℂ)) (mu : X → ℂ) (u : V) (x : X) :
    ‖weighted d mu u x‖ = ‖mu x‖ * ‖d u x‖ := by
  simp [weighted, norm_mul, abs_of_nonneg (norm_nonneg (mu x))]

theorem weighted_memLp (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ))
    (hd : ∀ u, MemLp (d u) 2 vol) (mu : X → ℂ) (k : ℝ) (hk : 0 ≤ k)
    (hmu : AEStronglyMeasurable mu vol) (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k) (u : V) :
    MemLp (weighted d mu u) 2 vol := by
  apply ((hd u).norm.const_mul k).mono'
  · have h := (Complex.continuous_ofReal.measurable.comp_aemeasurable hmu.norm.aemeasurable).fun_mul (hd u).aestronglyMeasurable.aemeasurable
    exact h.aestronglyMeasurable
  · filter_upwards [hm] with x hx
    rw [weighted_norm]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

theorem weighted_energy_le (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ))
    (hd : ∀ u, MemLp (d u) 2 vol) (mu : X → ℂ) (k : ℝ) (hk : 0 ≤ k)
    (hmu : AEStronglyMeasurable mu vol) (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k) (u : V) :
    GradientForm.energy vol (weighted d mu u) ≤ k ^ 2 * GradientForm.energy vol (d u) := by
  have hw := weighted_memLp vol d hd mu k hk hmu hm u
  unfold GradientForm.energy
  rw [show k ^ 2 * (4 * ∫ x, ‖d u x‖ ^ 2 ∂vol) =
    4 * (∫ x, k ^ 2 * ‖d u x‖ ^ 2 ∂vol) by rw [integral_const_mul]; ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 4)
  apply integral_mono_ae (hw.integrable_norm_pow (by decide))
    ((hd u).integrable_norm_pow (by decide) |>.const_mul _)
  filter_upwards [hm] with x hx
  rw [weighted_norm, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith [norm_nonneg (mu x), mul_nonneg (sub_nonneg.mpr hx) (add_nonneg hk (norm_nonneg (mu x)))]

theorem weighted_sqrt_le (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ))
    (hd : ∀ u, MemLp (d u) 2 vol) (mu : X → ℂ) (k : ℝ) (hk : 0 ≤ k)
    (hmu : AEStronglyMeasurable mu vol) (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k) (u : V) :
    Real.sqrt (GradientForm.energy vol (weighted d mu u)) ≤
      k * Real.sqrt (GradientForm.energy vol (d u)) := by
  have h := Real.sqrt_le_sqrt (weighted_energy_le vol d hd mu k hk hmu hm u)
  simpa only [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk] using h

/-- Pointwise identification of the cubic coefficient in the manuscript. -/
theorem cubic_product (mu a b : ℂ) :
    (mu * ((‖mu‖ : ℂ) * a) * ((‖mu‖ : ℂ) * b)).re =
      ‖mu‖ ^ 2 * (mu * a * b).re := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem remainder_split (mu a : ℂ) (hm : ‖mu‖ < 1) :
    NonlinearEnergy.remainderDensity mu a =
      8 * ‖(‖mu‖ : ℂ) * a‖ ^ 2 -
        8 * (mu * ((‖mu‖ : ℂ) * a) * ((‖mu‖ : ℂ) * a)).re +
          NonlinearEnergy.remainderDensity mu ((‖mu‖ : ℂ) * a) := by
  have hd : 1 - ‖mu‖ ^ 2 ≠ 0 := by
    have h := mul_pos (sub_pos.mpr hm) (by linarith [norm_nonneg mu] : 0 < 1 + ‖mu‖)
    nlinarith
  unfold NonlinearEnergy.remainderDensity
  rw [cubic_product]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg mu), mul_pow]
  field_simp [hd]
  <;> ring

variable (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ)) (hd : ∀ u, MemLp (d u) 2 vol)
  (mu : X → ℂ) (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
  (hmu : AEStronglyMeasurable mu vol) (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k)

local notation "dw" => weighted d mu
local notation "hw" => weighted_memLp vol d hd mu k hk hmu hm

def quadratic : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := (2 : ℝ) • NonlinearForm.integralForm vol dw hw
def cubic : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := GradientForm.l2Form vol dw hw mu k hmu hm
def quartic : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := NonlinearRemainder.form vol dw hw mu k hk hk1 hmu hm

theorem quadratic_apply (u v : V) : quadratic vol d hd mu k hk hmu hm u v =
    2 * NonlinearForm.integralForm vol dw hw u v := by
  simp [quadratic, LinearMap.smul_apply]

theorem quadratic_diag (u : V) : quadratic vol d hd mu k hk hmu hm u u =
    8 * ∫ x, ‖mu x‖ ^ 2 * ‖d u x‖ ^ 2 ∂vol := by
  rw [quadratic_apply, NonlinearForm.integralForm_diag, GradientForm.energy]
  simp only [weighted_norm, mul_pow]
  ring

theorem cubic_apply (u v : V) : cubic vol d hd mu k hk hmu hm u v =
    -8 * ∫ x, ‖mu x‖ ^ 2 * (mu x * d u x * d v x).re ∂vol := by
  change FormPullback.variation vol mu (dw u) (dw v) = _
  unfold FormPullback.variation
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => cubic_product (mu x) (d u x) (d v x))

theorem quartic_diag (u : V) : quartic vol d hd mu k hk hk1 hmu hm u u =
    NonlinearEnergy.remainder vol mu (dw u) :=
  NonlinearRemainder.form_diag vol dw hw mu k hk hk1 hmu hm u

theorem energy_decomposition (u : V) : NonlinearEnergy.energy vol mu (d u) =
    GradientForm.energy vol (d u) + FormPullback.variation vol mu (d u) (d u) +
      quadratic vol d hd mu k hk hmu hm u u + cubic vol d hd mu k hk hmu hm u u +
        quartic vol d hd mu k hk hk1 hmu hm u u := by
  rw [NonlinearEnergy.energy_decomposition hk hk1 hmu hm (hd u)]
  have hsplit : NonlinearEnergy.remainder vol mu (d u) =
      2 * GradientForm.energy vol (dw u) + FormPullback.variation vol mu (dw u) (dw u) +
        NonlinearEnergy.remainder vol mu (dw u) := by
    have hs := (hw u).integrable_norm_pow (by decide : 2 ≠ 0)
    have hv := GradientForm.variation_integrable hmu hm (hw u) (hw u)
    have hr := NonlinearEnergy.remainder_integrable hk hk1 hmu hm (hw u)
    unfold NonlinearEnergy.remainder GradientForm.energy FormPullback.variation
    calc
      _ = ∫ x, (8 * ‖dw u x‖ ^ 2 - 8 * (mu x * dw u x * dw u x).re) +
          NonlinearEnergy.remainderDensity (mu x) (dw u x) ∂vol := by
        apply integral_congr_ae
        filter_upwards [hm] with x hx
        exact remainder_split _ _ (hx.trans_lt hk1)
      _ = _ := by
        rw [integral_add (f := fun x => 8 * ‖dw u x‖ ^ 2 - 8 * (mu x * dw u x * dw u x).re)
          ((hs.const_mul 8).sub (hv.const_mul 8)) hr,
          integral_sub (f := fun x => 8 * ‖dw u x‖ ^ 2)
            (g := fun x => 8 * (mu x * dw u x * dw u x).re)
            (hs.const_mul 8) (hv.const_mul 8), integral_const_mul, integral_const_mul]
        ring
  rw [hsplit]
  rw [quadratic_apply, NonlinearForm.integralForm_diag, quartic_diag]
  change _ = GradientForm.energy vol (d u) + FormPullback.variation vol mu (d u) (d u) +
    2 * GradientForm.energy vol (dw u) + FormPullback.variation vol mu (dw u) (dw u) +
      NonlinearEnergy.remainder vol mu (dw u)
  ring

theorem quadratic_symm (u v : V) : quadratic vol d hd mu k hk hmu hm u v =
    quadratic vol d hd mu k hk hmu hm v u := by
  rw [quadratic_apply, quadratic_apply, NonlinearForm.integralForm_symm]

theorem cubic_symm (u v : V) : cubic vol d hd mu k hk hmu hm u v =
    cubic vol d hd mu k hk hmu hm v u := FormPullback.variation_symm vol mu (dw u) (dw v)

theorem quartic_symm (u v : V) : quartic vol d hd mu k hk hk1 hmu hm u v =
    quartic vol d hd mu k hk hk1 hmu hm v u :=
  NonlinearRemainder.form_symm vol dw hw mu k hk hk1 hmu hm u v

theorem quartic_nonneg (u : V) : 0 ≤ quartic vol d hd mu k hk hk1 hmu hm u u :=
  NonlinearRemainder.form_nonneg vol dw hw mu k hk hk1 hmu hm u

theorem quartic_bound (u : V) : quartic vol d hd mu k hk hk1 hmu hm u u ≤
    (2 * k ^ 4 / (1 - k)) * GradientForm.energy vol (d u) := by
  calc
    _ ≤ NonlinearRemainder.constant k * GradientForm.energy vol (dw u) :=
      NonlinearRemainder.form_diag_le vol dw hw mu k hk hk1 hmu hm u
    _ ≤ NonlinearRemainder.constant k * (k ^ 2 * GradientForm.energy vol (d u)) :=
      mul_le_mul_of_nonneg_left (weighted_energy_le vol d hd mu k hk hmu hm u)
        (NonlinearRemainder.constant_nonneg k hk1)
    _ = _ := by unfold NonlinearRemainder.constant; ring

include hd hk hmu hm in
/-- Converts the weighted-energy bounds to the unweighted energy convention. -/
theorem unweight_bound (M : ℝ) (hM : 0 ≤ M) (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hb : ∀ u v, |b u v| ≤ M * Real.sqrt (GradientForm.energy vol (dw u)) *
      Real.sqrt (GradientForm.energy vol (dw v))) (u v : V) :
    |b u v| ≤ (M * k ^ 2) * Real.sqrt (GradientForm.energy vol (d u)) *
      Real.sqrt (GradientForm.energy vol (d v)) := by
  apply (hb u v).trans
  calc
    _ ≤ M * (k * Real.sqrt (GradientForm.energy vol (d u))) *
        (k * Real.sqrt (GradientForm.energy vol (d v))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (weighted_sqrt_le vol d hd mu k hk hmu hm u) hM)
        (weighted_sqrt_le vol d hd mu k hk hmu hm v) (Real.sqrt_nonneg _)
        (mul_nonneg hM (mul_nonneg hk (Real.sqrt_nonneg _)))
    _ = _ := by ring

theorem quadratic_domination (u v : V) : |quadratic vol d hd mu k hk hmu hm u v| ≤
    (2 * k ^ 2) * Real.sqrt (GradientForm.energy vol (d u)) *
      Real.sqrt (GradientForm.energy vol (d v)) := by
  apply unweight_bound vol d hd mu k hk hmu hm 2 (by norm_num) (quadratic vol d hd mu k hk hmu hm)
  intro x y
  rw [quadratic_apply, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
  nlinarith [NonlinearForm.integralForm_cauchy vol dw hw x y]

theorem cubic_domination (u v : V) : |cubic vol d hd mu k hk hmu hm u v| ≤
    (2 * k ^ 3) * Real.sqrt (GradientForm.energy vol (d u)) *
      Real.sqrt (GradientForm.energy vol (d v)) := by
  have h := unweight_bound vol d hd mu k hk hmu hm (2 * k) (by positivity)
    (cubic vol d hd mu k hk hmu hm)
    (fun x y => GradientForm.variation_le_energy hk hmu hm (hw x) (hw y)) u v
  convert h using 1 <;> ring

theorem quartic_domination (u v : V) : |quartic vol d hd mu k hk hk1 hmu hm u v| ≤
    (2 * k ^ 4 / (1 - k)) * Real.sqrt (GradientForm.energy vol (d u)) *
      Real.sqrt (GradientForm.energy vol (d v)) := by
  have h := unweight_bound vol d hd mu k hk hmu hm (NonlinearRemainder.constant k)
    (NonlinearRemainder.constant_nonneg k hk1) (quartic vol d hd mu k hk hk1 hmu hm)
    (NonlinearRemainder.form_domination vol dw hw mu k hk hk1 hmu hm) u v
  convert h using 1 <;> unfold NonlinearRemainder.constant <;> ring

theorem remainder_decomposition : NonlinearRemainder.form vol d hd mu k hk hk1 hmu hm =
    quadratic vol d hd mu k hk hmu hm + cubic vol d hd mu k hk hmu hm +
      quartic vol d hd mu k hk hk1 hmu hm := by
  have hdiag (u : V) : NonlinearRemainder.form vol d hd mu k hk hk1 hmu hm u u =
      quadratic vol d hd mu k hk hmu hm u u + cubic vol d hd mu k hk hmu hm u u +
        quartic vol d hd mu k hk hk1 hmu hm u u := by
    have h := energy_decomposition vol d hd mu k hk hk1 hmu hm u
    have h0 := NonlinearEnergy.energy_decomposition hk hk1 hmu hm (hd u)
    rw [NonlinearRemainder.form_diag]
    linarith
  ext u v
  have h := hdiag (u + v)
  simp only [map_add, LinearMap.add_apply] at h
  rw [NonlinearRemainder.form_symm vol d hd mu k hk hk1 hmu hm v u,
    quadratic_symm vol d hd mu k hk hmu hm v u,
    cubic_symm vol d hd mu k hk hmu hm v u,
    quartic_symm vol d hd mu k hk hk1 hmu hm v u] at h
  have hu := hdiag u
  have hv := hdiag v
  change NonlinearRemainder.form vol d hd mu k hk hk1 hmu hm u v =
    quadratic vol d hd mu k hk hmu hm u v + cubic vol d hd mu k hk hmu hm u v +
      quartic vol d hd mu k hk hk1 hmu hm u v
  linarith

/-- Exact bilinear expansion of the actual deformed L² pairing. -/
theorem form_decomposition :
    NonlinearForm.integralForm vol (NonlinearForm.deformedGradient d mu)
        (NonlinearForm.deformed_memLp d hd mu k hk hk1 hmu hm) =
      NonlinearForm.integralForm vol d hd + GradientForm.l2Form vol d hd mu k hmu hm +
        quadratic vol d hd mu k hk hmu hm + cubic vol d hd mu k hk hmu hm +
          quartic vol d hd mu k hk hk1 hmu hm := by
  have h := remainder_decomposition vol d hd mu k hk hk1 hmu hm
  unfold NonlinearRemainder.form at h
  ext u v
  have hh := congrArg (fun f : V →ₗ[ℝ] V →ₗ[ℝ] ℝ => f u v) h
  change NonlinearForm.integralForm vol (NonlinearForm.deformedGradient d mu) _ u v -
      NonlinearForm.integralForm vol d hd u v - FormPullback.variation vol mu (d u) (d v) =
    quadratic vol d hd mu k hk hmu hm u v + cubic vol d hd mu k hk hmu hm u v +
      quartic vol d hd mu k hk hk1 hmu hm u v at hh
  change NonlinearForm.integralForm vol (NonlinearForm.deformedGradient d mu) _ u v =
    NonlinearForm.integralForm vol d hd u v + FormPullback.variation vol mu (d u) (d v) +
      quadratic vol d hd mu k hk hmu hm u v + cubic vol d hd mu k hk hmu hm u v +
        quartic vol d hd mu k hk hk1 hmu hm u v
  linarith

theorem quartic_transfer (u v u' v' : V) (Eu Ev : ℝ)
    (hEu : GradientForm.energy vol (d (u' - u)) ≤ Eu)
    (hEv : GradientForm.energy vol (d (v' - v)) ≤ Ev) :
    |quartic vol d hd mu k hk hk1 hmu hm u' v' - quartic vol d hd mu k hk hk1 hmu hm u v| ≤
      (2 * k ^ 4 / (1 - k)) *
        (Real.sqrt Eu * Real.sqrt (GradientForm.energy vol (d v)) +
          Real.sqrt (GradientForm.energy vol (d u)) * Real.sqrt Ev + Real.sqrt Eu * Real.sqrt Ev) := by
  have h := BilinearTransfer.transfer_of_energy_le (NonlinearForm.integralForm vol d hd)
    (quartic vol d hd mu k hk hk1 hmu hm) (2 * k ^ 4 / (1 - k)) (by positivity)
    (fun x y => by
      rw [NonlinearForm.integralForm_diag, NonlinearForm.integralForm_diag]
      exact quartic_domination vol d hd mu k hk hk1 hmu hm x y) u v u' v' Eu Ev
    (by simpa only [NonlinearForm.integralForm_diag] using hEu)
    (by simpa only [NonlinearForm.integralForm_diag] using hEv)
  simpa only [NonlinearForm.integralForm_diag] using h

end Bolza.HigherEnergy

namespace Bolza.HigherEnergy
open Complex MeasureTheory
open scoped ENNReal

def modelQuadratic : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ :=
  quadratic (Measure.dirac (0 : ℝ)) NonlinearRemainder.imaginaryGradient
    NonlinearRemainder.imaginary_memLp (fun _ => (1 / 4 : ℂ)) (1 / 4)
    (by norm_num) aestronglyMeasurable_const GradientForm.quarter_bound

def modelCubic : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ :=
  cubic (Measure.dirac (0 : ℝ)) NonlinearRemainder.imaginaryGradient
    NonlinearRemainder.imaginary_memLp (fun _ => (1 / 4 : ℂ)) (1 / 4)
    (by norm_num) aestronglyMeasurable_const GradientForm.quarter_bound

def modelQuartic : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ :=
  quartic (Measure.dirac (0 : ℝ)) NonlinearRemainder.imaginaryGradient
    NonlinearRemainder.imaginary_memLp (fun _ => (1 / 4 : ℂ)) (1 / 4)
    (by norm_num) (by norm_num) aestronglyMeasurable_const GradientForm.quarter_bound

theorem model_quadratic : modelQuadratic 1 1 = 1 / 8 := by
  unfold modelQuadratic
  rw [quadratic_diag]
  norm_num [NonlinearRemainder.imaginaryGradient, GradientForm.normalizedGradient,
    GradientForm.realDirection, norm_div, norm_mul]

theorem model_cubic : modelCubic 1 1 = 1 / 32 := by
  unfold modelCubic
  rw [cubic_apply]
  norm_num [NonlinearRemainder.imaginaryGradient, GradientForm.normalizedGradient,
    GradientForm.realDirection, Complex.mul_re, Complex.mul_im]

theorem model_quartic : modelQuartic 1 1 = 1 / 96 := by
  have h := congrArg (fun f : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ => f 1 1)
    (remainder_decomposition (Measure.dirac (0 : ℝ)) NonlinearRemainder.imaginaryGradient
      NonlinearRemainder.imaginary_memLp (fun _ => (1 / 4 : ℂ)) (1 / 4)
      (by norm_num) (by norm_num) aestronglyMeasurable_const GradientForm.quarter_bound)
  change NonlinearRemainder.modelForm 1 1 = modelQuadratic 1 1 + modelCubic 1 1 + modelQuartic 1 1 at h
  rw [NonlinearRemainder.model_unit, model_quadratic, model_cubic] at h
  linarith

theorem model_quartic_sharp : modelQuartic 1 1 =
    (2 * (1 / 4 : ℝ) ^ 4 / (1 - 1 / 4)) *
      GradientForm.energy (Measure.dirac (0 : ℝ)) (NonlinearRemainder.imaginaryGradient 1) := by
  rw [model_quartic, NonlinearRemainder.imaginary_energy]
  norm_num

end Bolza.HigherEnergy

namespace Bolza.FormTransfer
open MeasureTheory
open scoped InnerProductSpace
variable {X U H n : Type*} [MeasurableSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [Fintype n] [DecidableEq n]
  (b : OrthonormalBasis n ℝ U) (V E : Submodule ℝ H) [E.HasOrthogonalProjection]
  (Q : U →ₗᵢ[ℝ] H) (hQ : ∀ x, Q x ∈ V)
  (hpres : ∀ v : V, E.starProjection (v : H) ∈ V)
  (q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Λ : ℝ)
  (hsym : ∀ u v, q u v = q v u)
  (heigen : ∀ (e v : V), (e : H) ∈ E → q e v = Λ * ⟪e, v⟫_ℝ)
  (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ)) (hd : ∀ u, MemLp (d u) 2 vol)
  (hD : ∀ u, q u u = GradientForm.energy vol (d u))
  (mu : X → ℂ) (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
  (hmu : AEStronglyMeasurable mu vol) (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k)

include hsym heigen hD in
/-- The actual R₄ form feeds the already constructed polar transfer. The
ambient L² norm and Dirichlet energy remain distinct in this statement. -/
theorem polar_quartic_transfer (γ : ℝ) (hγ : 0 < γ) (hΛ : 0 ≤ Λ)
    (hgap : ∀ w : V, (w : H) ∈ Eᗮ → (Λ + γ) * ‖w‖ ^ 2 ≤ q w w)
    (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε < 1) (hleak : ‖Gram.leakageOperator E Q‖ ≤ ε) (x y : U) :
    |HigherEnergy.quartic vol d hd mu k hk hk1 hmu hm
        (normalizedTrial b V E Q hQ hpres x) (normalizedTrial b V E Q hQ hpres y) -
      HigherEnergy.quartic vol d hd mu k hk hk1 hmu hm (trial V Q hQ x) (trial V Q hQ y)| ≤
      (2 * k ^ 4 / (1 - k)) *
        (Real.sqrt (polarEnergyBudget V Q hQ q Λ γ ε x) *
            Real.sqrt (q (trial V Q hQ y) (trial V Q hQ y)) +
          Real.sqrt (q (trial V Q hQ x) (trial V Q hQ x)) *
            Real.sqrt (polarEnergyBudget V Q hQ q Λ γ ε y) +
          Real.sqrt (polarEnergyBudget V Q hQ q Λ γ ε x) *
            Real.sqrt (polarEnergyBudget V Q hQ q Λ γ ε y)) := by
  apply polar_bilinear_transfer b V E Q hQ hpres q Λ hsym heigen γ hγ hΛ hgap
    ε hε hε1 hleak _ _ (div_nonneg (by positivity) (sub_nonneg.mpr hk1.le))
  intro u v
  rw [hD u, hD v]
  exact HigherEnergy.quartic_domination vol d hd mu k hk hk1 hmu hm u v

include hsym heigen hD in
theorem polar_quartic_trace (γ : ℝ) (hγ : 0 < γ) (hΛ : 0 ≤ Λ)
    (hgap : ∀ w : V, (w : H) ∈ Eᗮ → (Λ + γ) * ‖w‖ ^ 2 ≤ q w w)
    (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε < 1) (hleak : ‖Gram.leakageOperator E Q‖ ≤ ε) :
    |(TestForms.matrix b (normalizedTrialLinearMap b V E Q hQ hpres)
        (HigherEnergy.quartic vol d hd mu k hk hk1 hmu hm)).trace -
      (TestForms.matrix b (trialLinearMap V Q hQ)
        (HigherEnergy.quartic vol d hd mu k hk hk1 hmu hm)).trace| ≤
      traceBudget b V Q hQ q Λ γ ε ((2 * k ^ 4 / (1 - k))) := by
  apply polar_trace_transfer b V E Q hQ hpres q Λ hsym heigen γ hγ hΛ hgap
    ε hε hε1 hleak _ _ (div_nonneg (by positivity) (sub_nonneg.mpr hk1.le))
  intro u v
  rw [hD u, hD v]
  exact HigherEnergy.quartic_domination vol d hd mu k hk hk1 hmu hm u v

end Bolza.FormTransfer

namespace Bolza.HigherEnergy
open Complex MeasureTheory
open scoped ENNReal

/-- A complex coefficient example that detects replacing |mu| by mu. -/
def phaseGradient : ℝ →ₗ[ℝ] (ℝ → ℂ) :=
  GradientForm.normalizedGradient GradientForm.realDirection (-GradientForm.realDirection)

theorem phase_memLp (u : ℝ) : MemLp (phaseGradient u) 2 (Measure.dirac (0 : ℝ)) := by
  apply GradientForm.normalizedGradient_memLp
  · intro v; exact memLp_const v
  · intro v
    simpa [GradientForm.realDirection] using
      (memLp_const (μ := Measure.dirac (0 : ℝ)) (p := (2 : ℝ≥0∞)) (-v))

theorem phase_bound : ∀ᵐ x : ℝ ∂Measure.dirac 0, ‖(I / 4 : ℂ)‖ ≤ (1 / 4 : ℝ) := by
  filter_upwards [] with x
  norm_num [norm_div]

theorem phase_cubic :
    cubic (Measure.dirac (0 : ℝ)) phaseGradient phase_memLp (fun _ => I / 4) (1 / 4)
      (by norm_num) aestronglyMeasurable_const phase_bound 1 1 = 1 / 16 := by
  rw [cubic_apply]
  norm_num [phaseGradient, GradientForm.normalizedGradient, GradientForm.realDirection,
    norm_div, Complex.mul_re, Complex.mul_im]

end Bolza.HigherEnergy

namespace Bolza.FullResolvent
open Complex MeasureTheory
open scoped ENNReal InnerProductSpace
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [CompleteSpace V]
variable (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ)) (hd : ∀ u, MemLp (d u) 2 vol)
  (mu : X → ℂ) (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
  (hmu : AEStronglyMeasurable mu vol) (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k)
  (hE : ∀ u, GradientForm.energy vol (d u) = ‖u‖ ^ 2)

theorem perturbation_higher_pairing (u v : V) :
    perturbation vol d hd mu k hk hk1 hmu hm hE u v =
      FormPullback.variation vol mu (d u) (d v) +
        HigherEnergy.quadratic vol d hd mu k hk hmu hm u v +
        HigherEnergy.cubic vol d hd mu k hk hmu hm u v +
        HigherEnergy.quartic vol d hd mu k hk hk1 hmu hm u v := by
  rw [perturbation_decomposition]
  change FormPullback.variation vol mu (d u) (d v) +
      NonlinearRemainder.form vol d hd mu k hk hk1 hmu hm u v = _
  have h := congrArg (fun f : V →ₗ[ℝ] V →ₗ[ℝ] ℝ => f u v)
    (HigherEnergy.remainder_decomposition vol d hd mu k hk hk1 hmu hm)
  change NonlinearRemainder.form vol d hd mu k hk hk1 hmu hm u v =
    HigherEnergy.quadratic vol d hd mu k hk hmu hm u v +
      HigherEnergy.cubic vol d hd mu k hk hmu hm u v +
        HigherEnergy.quartic vol d hd mu k hk hk1 hmu hm u v at h
  linarith

/-- The actual nonlinear inverse, with all three higher energy forms exposed. -/
theorem resolvent_pairing_higher (chi psi : V) :
    ⟪chi, (NonlinearForm.coerciveForm vol d hd mu k hk hk1 hmu hm hE).inverse psi⟫_ℝ =
      ⟪chi, psi⟫_ℝ - FormPullback.variation vol mu (d psi) (d chi) -
        HigherEnergy.quadratic vol d hd mu k hk hmu hm psi chi -
        HigherEnergy.cubic vol d hd mu k hk hmu hm psi chi -
        HigherEnergy.quartic vol d hd mu k hk hk1 hmu hm psi chi +
        ⟪representative (perturbation vol d hd mu k hk hk1 hmu hm hE) chi,
          (NonlinearForm.coerciveForm vol d hd mu k hk hk1 hmu hm hE).inverse
            (representative (perturbation vol d hd mu k hk hk1 hmu hm hE) psi)⟫_ℝ := by
  rw [resolvent_pairing, perturbation_higher_pairing]
  ring

end Bolza.FullResolvent
