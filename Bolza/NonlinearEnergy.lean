/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.GradientForm

@[expose] public section
noncomputable section
namespace Bolza.NonlinearEnergy
open Complex MeasureTheory
open scoped ComplexConjugate ENNReal

/-- The full Dirichlet density in orthonormal coefficient frames. For a real
test function a=f_z/sqrt(rho), the other Wirtinger coefficient is conj(a). -/
def density (mu a : ℂ) : ℝ := 4 * ‖conj a - mu * a‖ ^ 2 / (1 - ‖mu‖ ^ 2)

def remainderDensity (mu a : ℂ) : ℝ :=
  8 * ‖mu‖ ^ 2 * (‖a‖ ^ 2 - (mu * a * a).re) / (1 - ‖mu‖ ^ 2)

theorem norm_square (mu a : ℂ) :
    ‖conj a - mu * a‖ ^ 2 = (1 + ‖mu‖ ^ 2) * ‖a‖ ^ 2 - 2 * (mu * a * a).re := by
  have hc : (conj a * conj (mu * a)).re = (mu * a * a).re := by
    simp only [map_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_conj, Complex.normSq_mul,
    hc, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  ring

theorem product_re_bound (mu a : ℂ) : |(mu * a * a).re| ≤ ‖mu‖ * ‖a‖ ^ 2 := by
  calc
    _ ≤ ‖mu * a * a‖ := Complex.abs_re_le_norm _
    _ = _ := by rw [norm_mul, norm_mul]; ring

theorem density_decomposition (mu a : ℂ) (hm : ‖mu‖ < 1) :
    density mu a = 4 * ‖a‖ ^ 2 - 8 * (mu * a * a).re + remainderDensity mu a := by
  have hd : 1 - ‖mu‖ ^ 2 ≠ 0 := by
    have h := mul_pos (sub_pos.mpr hm) (by linarith [norm_nonneg mu] : 0 < 1 + ‖mu‖)
    nlinarith
  unfold density remainderDensity
  rw [norm_square]
  field_simp [hd]
  <;> ring

theorem remainder_bounds_self (mu a : ℂ) (hm : ‖mu‖ < 1) :
    0 ≤ remainderDensity mu a ∧
      remainderDensity mu a ≤ (8 * ‖mu‖ ^ 2 / (1 - ‖mu‖)) * ‖a‖ ^ 2 := by
  have ht := norm_nonneg mu
  have hs := sq_nonneg ‖a‖
  have hw := abs_le.mp (product_re_bound mu a)
  have hd : 0 < 1 - ‖mu‖ ^ 2 := by
    have h := mul_pos (sub_pos.mpr hm) (by linarith : 0 < 1 + ‖mu‖)
    nlinarith
  have h1 : 0 < 1 - ‖mu‖ := sub_pos.mpr hm
  constructor
  · unfold remainderDensity
    apply div_nonneg _ hd.le
    apply mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    nlinarith [mul_nonneg (sub_nonneg.mpr hm.le) hs]
  · calc
      remainderDensity mu a ≤
          8 * ‖mu‖ ^ 2 * ((1 + ‖mu‖) * ‖a‖ ^ 2) / (1 - ‖mu‖ ^ 2) := by
        apply div_le_div_of_nonneg_right _ hd.le
        exact mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by field_simp [ne_of_gt hd, ne_of_gt h1] <;> ring

theorem remainder_bounds (mu a : ℂ) (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1) (hm : ‖mu‖ ≤ k) :
    0 ≤ remainderDensity mu a ∧
      remainderDensity mu a ≤ (8 * k ^ 2 / (1 - k)) * ‖a‖ ^ 2 := by
  have ht : ‖mu‖ < 1 := hm.trans_lt hk1
  have hsq : ‖mu‖ ^ 2 ≤ k ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (add_nonneg hk (norm_nonneg mu))]
  have hratio : ‖mu‖ ^ 2 / (1 - ‖mu‖) ≤ k ^ 2 / (1 - k) := by
    apply (div_le_div_iff₀ (sub_pos.mpr ht) (sub_pos.mpr hk1)).mpr
    calc
      ‖mu‖ ^ 2 * (1 - k) ≤ k ^ 2 * (1 - k) :=
        mul_le_mul_of_nonneg_right hsq (sub_nonneg.mpr hk1.le)
      _ ≤ k ^ 2 * (1 - ‖mu‖) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  refine ⟨(remainder_bounds_self mu a ht).1, (remainder_bounds_self mu a ht).2.trans ?_⟩
  have h := mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 8)
  exact mul_le_mul_of_nonneg_right (by simpa only [mul_div_assoc] using h) (sq_nonneg _)

theorem density_bounds_self (mu a : ℂ) (hm : ‖mu‖ < 1) :
    ((1 - ‖mu‖) / (1 + ‖mu‖)) * (4 * ‖a‖ ^ 2) ≤ density mu a ∧
      density mu a ≤ ((1 + ‖mu‖) / (1 - ‖mu‖)) * (4 * ‖a‖ ^ 2) := by
  have ht := norm_nonneg mu
  have hd : 0 < 1 - ‖mu‖ ^ 2 := by
    have h := mul_pos (sub_pos.mpr hm) (by linarith : 0 < 1 + ‖mu‖)
    nlinarith
  have hplus : 0 < 1 + ‖mu‖ := by linarith
  have hminus : 0 < 1 - ‖mu‖ := sub_pos.mpr hm
  have hw := abs_le.mp (product_re_bound mu a)
  unfold density
  rw [norm_square]
  constructor
  · calc
      _ = (4 * (1 - ‖mu‖) ^ 2 * ‖a‖ ^ 2) / (1 - ‖mu‖ ^ 2) := by field_simp [ne_of_gt hd, ne_of_gt hplus, ne_of_gt hminus] <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith [hw.2]) hd.le
  · calc
      _ ≤ (4 * (1 + ‖mu‖) ^ 2 * ‖a‖ ^ 2) / (1 - ‖mu‖ ^ 2) :=
        div_le_div_of_nonneg_right (by nlinarith [hw.1]) hd.le
      _ = _ := by field_simp [ne_of_gt hd, ne_of_gt hplus, ne_of_gt hminus] <;> ring

theorem density_bounds (mu a : ℂ) (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1) (hm : ‖mu‖ ≤ k) :
    ((1 - k) / (1 + k)) * (4 * ‖a‖ ^ 2) ≤ density mu a ∧
      density mu a ≤ ((1 + k) / (1 - k)) * (4 * ‖a‖ ^ 2) := by
  have ht := norm_nonneg mu
  have hself := density_bounds_self mu a (hm.trans_lt hk1)
  constructor
  · apply le_trans _ hself.1
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by norm_num) (sq_nonneg _))
    apply (div_le_div_iff₀ (by linarith : 0 < 1 + k) (by linarith : 0 < 1 + ‖mu‖)).mpr
    nlinarith
  · apply le_trans hself.2
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by norm_num) (sq_nonneg _))
    apply (div_le_div_iff₀ (by linarith : 0 < 1 - ‖mu‖) (by linarith : 0 < 1 - k)).mpr
    nlinarith

variable {X : Type*} [MeasurableSpace X]

def energy (vol : Measure X) (mu a : X → ℂ) : ℝ := ∫ x, density (mu x) (a x) ∂vol
def remainder (vol : Measure X) (mu a : X → ℂ) : ℝ := ∫ x, remainderDensity (mu x) (a x) ∂vol

theorem density_integrable {vol : Measure X} {mu a : X → ℂ} {k : ℝ}
    (hk : 0 ≤ k) (hk1 : k < 1) (hmu : AEStronglyMeasurable mu vol)
    (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k) (ha : MemLp a 2 vol) :
    Integrable (fun x => density (mu x) (a x)) vol := by
  apply ((ha.integrable_norm_pow (by decide : 2 ≠ 0)).const_mul
    (((1 + k) / (1 - k)) * 4)).mono'
  · unfold density
    have ha' := ha.aestronglyMeasurable.aemeasurable
    have hm' := hmu.aemeasurable
    have hc := Complex.continuous_conj.measurable.comp_aemeasurable ha'
    simpa only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply, Function.comp_def] using
      ((aemeasurable_const.fun_mul ((hc.fun_sub (hm'.fun_mul ha')).norm.pow_const (2 : ℕ))).fun_div
        (aemeasurable_const.fun_sub (hm'.norm.pow_const (2 : ℕ)))).aestronglyMeasurable
  · filter_upwards [hm] with x hx
    have h := density_bounds (mu x) (a x) k hk hk1 hx
    have hp : 0 ≤ density (mu x) (a x) := by
      unfold density
      exact div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by
        have ht1 := hx.trans_lt hk1
        have hp := mul_pos (sub_pos.mpr ht1) (by linarith [norm_nonneg (mu x)] : 0 < 1 + ‖mu x‖)
        nlinarith)
    rw [Real.norm_eq_abs, abs_of_nonneg hp]
    simpa only [mul_assoc] using h.2

theorem remainder_integrable {vol : Measure X} {mu a : X → ℂ} {k : ℝ}
    (hk : 0 ≤ k) (hk1 : k < 1) (hmu : AEStronglyMeasurable mu vol)
    (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k) (ha : MemLp a 2 vol) :
    Integrable (fun x => remainderDensity (mu x) (a x)) vol := by
  apply ((ha.integrable_norm_pow (by decide : 2 ≠ 0)).const_mul (8 * k ^ 2 / (1 - k))).mono'
  · unfold remainderDensity
    have ha' := ha.aestronglyMeasurable.aemeasurable
    have hm' := hmu.aemeasurable
    have hw := Complex.continuous_re.measurable.comp_aemeasurable ((hm'.fun_mul ha').fun_mul ha')
    simpa only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply, Function.comp_def] using
      (((aemeasurable_const.fun_mul (hm'.norm.pow_const (2 : ℕ))).fun_mul
        ((ha'.norm.pow_const (2 : ℕ)).fun_sub hw)).fun_div
        (aemeasurable_const.fun_sub (hm'.norm.pow_const (2 : ℕ)))).aestronglyMeasurable
  · filter_upwards [hm] with x hx
    have h := remainder_bounds (mu x) (a x) k hk hk1 hx
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2

theorem energy_decomposition {vol : Measure X} {mu a : X → ℂ} {k : ℝ}
    (hk : 0 ≤ k) (hk1 : k < 1) (hmu : AEStronglyMeasurable mu vol)
    (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k) (ha : MemLp a 2 vol) :
    energy vol mu a = GradientForm.energy vol a + FormPullback.variation vol mu a a + remainder vol mu a := by
  have hs : Integrable (fun x => ‖a x‖ ^ 2) vol := ha.integrable_norm_pow (by decide)
  have hw := GradientForm.variation_integrable hmu hm ha ha
  have hr := remainder_integrable hk hk1 hmu hm ha
  unfold energy GradientForm.energy FormPullback.variation remainder
  calc
    _ = ∫ x, (4 * ‖a x‖ ^ 2 - 8 * (mu x * a x * a x).re) + remainderDensity (mu x) (a x) ∂vol := by
      apply integral_congr_ae
      filter_upwards [hm] with x hx
      exact density_decomposition _ _ (hx.trans_lt hk1)
    _ = _ := by
      rw [integral_add (f := fun x => 4 * ‖a x‖ ^ 2 - 8 * (mu x * a x * a x).re)
        ((hs.const_mul 4).sub (hw.const_mul 8)) hr,
        integral_sub (f := fun x => 4 * ‖a x‖ ^ 2) (g := fun x => 8 * (mu x * a x * a x).re)
          (hs.const_mul 4) (hw.const_mul 8), integral_const_mul, integral_const_mul]
      ring

theorem remainder_bound {vol : Measure X} {mu a : X → ℂ} {k : ℝ}
    (hk : 0 ≤ k) (hk1 : k < 1) (hmu : AEStronglyMeasurable mu vol)
    (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k) (ha : MemLp a 2 vol) :
    0 ≤ remainder vol mu a ∧
      remainder vol mu a ≤ (2 * k ^ 2 / (1 - k)) * GradientForm.energy vol a := by
  have hr := remainder_integrable hk hk1 hmu hm ha
  have hs : Integrable (fun x => ‖a x‖ ^ 2) vol := ha.integrable_norm_pow (by decide)
  constructor
  · exact integral_nonneg_of_ae (hm.mono (fun x hx => (remainder_bounds _ _ k hk hk1 hx).1))
  · calc
      _ ≤ ∫ x, (8 * k ^ 2 / (1 - k)) * ‖a x‖ ^ 2 ∂vol :=
        integral_mono_ae hr (hs.const_mul _) (hm.mono (fun x hx => (remainder_bounds _ _ k hk hk1 hx).2))
      _ = _ := by rw [integral_const_mul, GradientForm.energy]; ring

theorem energy_bounds {vol : Measure X} {mu a : X → ℂ} {k : ℝ}
    (hk : 0 ≤ k) (hk1 : k < 1) (hmu : AEStronglyMeasurable mu vol)
    (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k) (ha : MemLp a 2 vol) :
    ((1 - k) / (1 + k)) * GradientForm.energy vol a ≤ energy vol mu a ∧
      energy vol mu a ≤ ((1 + k) / (1 - k)) * GradientForm.energy vol a := by
  have hd := density_integrable hk hk1 hmu hm ha
  have hs : Integrable (fun x => 4 * ‖a x‖ ^ 2) vol :=
    (ha.integrable_norm_pow (by decide : 2 ≠ 0)).const_mul 4
  constructor
  · calc
      _ = ∫ x, ((1 - k) / (1 + k)) * (4 * ‖a x‖ ^ 2) ∂vol := by
        rw [integral_const_mul, integral_const_mul, GradientForm.energy]
      _ ≤ _ := integral_mono_ae (hs.const_mul _) hd
        (hm.mono (fun x hx => (density_bounds _ _ k hk hk1 hx).1))
  · calc
      _ ≤ ∫ x, ((1 + k) / (1 - k)) * (4 * ‖a x‖ ^ 2) ∂vol :=
        integral_mono_ae hd (hs.const_mul _) (hm.mono (fun x hx => (density_bounds _ _ k hk hk1 hx).2))
      _ = _ := by rw [integral_const_mul, integral_const_mul, GradientForm.energy]

theorem sharp_model :
    energy (Measure.dirac (0 : ℝ)) (fun _ => (1 / 4 : ℂ)) (fun _ => I) = 20 / 3 ∧
    remainder (Measure.dirac (0 : ℝ)) (fun _ => (1 / 4 : ℂ)) (fun _ => I) = 2 / 3 ∧
    remainder (Measure.dirac (0 : ℝ)) (fun _ => (1 / 4 : ℂ)) (fun _ => I) =
      (2 * (1 / 4 : ℝ) ^ 2 / (1 - 1 / 4)) *
        GradientForm.energy (Measure.dirac (0 : ℝ)) (fun _ => I) := by
  have hd : density (1 / 4 : ℂ) I = 20 / 3 := by
    unfold density
    rw [norm_square]
    norm_num [norm_div, Complex.mul_re, Complex.mul_im]
  have hr : remainderDensity (1 / 4 : ℂ) I = 2 / 3 := by
    norm_num [remainderDensity, norm_div, Complex.mul_re, Complex.mul_im]
  have he : energy (Measure.dirac (0 : ℝ)) (fun _ => (1 / 4 : ℂ)) (fun _ => I) = density (1 / 4 : ℂ) I := by
    simp [energy]
  have hre : remainder (Measure.dirac (0 : ℝ)) (fun _ => (1 / 4 : ℂ)) (fun _ => I) = remainderDensity (1 / 4 : ℂ) I := by
    simp [remainder]
  rw [he, hre, hd, hr]
  norm_num [GradientForm.energy]

theorem lower_sharp_model :
    energy (Measure.dirac (0 : ℝ)) (fun _ => (1 / 4 : ℂ)) (fun _ => 1) =
      ((1 - (1 / 4 : ℝ)) / (1 + 1 / 4)) *
        GradientForm.energy (Measure.dirac (0 : ℝ)) (fun _ => 1) := by
  have hd : density (1 / 4 : ℂ) 1 = 12 / 5 := by
    unfold density
    rw [norm_square]
    norm_num [norm_div, Complex.mul_re, Complex.mul_im]
  have he : energy (Measure.dirac (0 : ℝ)) (fun _ => (1 / 4 : ℂ)) (fun _ => 1) = density (1 / 4 : ℂ) 1 := by
    simp [energy]
  rw [he, hd]
  norm_num [GradientForm.energy]

end Bolza.NonlinearEnergy
