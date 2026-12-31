/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.ConvolutionLineTestChart
import Bolza.SpectralTrace.ConvolutionLineTestRows

/-! The horocycle transform intertwines native radial convolution and line convolution. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.ConvolutionLineTestHorocycle

open MeasureTheory
open scoped UpperHalfPlane
open ConvolutionLineTestChart ConvolutionLineTestRows
open SphericalTransformData
open AbelInversionTest (pointPairArg)

def hyperbolicConvolution (Φ Ψ : ℝ → ℝ) (w : ℍ) : ℂ :=
  ∫ z : ℍ, (radialKernel Φ UpperHalfPlane.I z : ℂ) * (radialKernel Ψ z w : ℂ)

/-- In the normalized horizontal variable, the half-density in the
horocycle transform is already included in the change of variable. -/
def horocycleTransform (K : ℍ → ℂ) (s : ℝ) : ℂ := ∫ x : ℝ, K (horocycle x s)

/-- The transform in the unscaled horizontal variable has the factor
`exp(-s/2)` from the horizontal differential at height `Real.exp s`. -/
theorem horocycleTransform_eq_unscaled (K : ℍ → ℂ) (s : ℝ) :
    horocycleTransform K s = Real.exp (-(s/2)) •
      ∫ x : ℝ, K (UpperHalfPlane.ofComplex (Complex.mk x (Real.exp s))) := by
  let F : ℝ → ℂ := fun x => K (UpperHalfPlane.ofComplex (Complex.mk x (Real.exp s)))
  have hpoint (x : ℝ) : K (horocycle x s) = F (x * Real.exp (s/2)) := by
    unfold F
    apply congrArg K
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (Real.exp_pos s)]
    apply UpperHalfPlane.ext_re_im
    · exact horocycle_re x s
    · exact horocycle_im x s
  calc
    horocycleTransform K s = ∫ x : ℝ, F (x * Real.exp (s/2)) := by
      simp only [horocycleTransform, hpoint]
    _ = Real.exp (-(s/2)) • ∫ x : ℝ, F x := by
      rw [Measure.integral_comp_mul_right F, abs_of_pos (inv_pos.mpr (Real.exp_pos _)), ← Real.exp_neg]
    _ = _ := rfl

private def integrand (Φ Ψ : ℝ → ℝ) (s : ℝ) (q : (ℝ × ℝ) × ℝ) : ℂ :=
  row Φ q.1 * ((Real.exp (q.1.2/2))⁻¹ •
    row Ψ (shifted (horocycle q.1.1 q.1.2) s q.2, s-q.1.2))

private theorem log_horocycle (p : ℝ × ℝ) : Real.log (horocycle p.1 p.2).im = p.2 := by
  rw [horocycle_im, Real.log_exp]

private theorem integrand_measurable {Φ Ψ : ℝ → ℝ} (hΦ : Measurable Φ)
    (hΨ : Measurable Ψ) (s : ℝ) : Measurable (integrand Φ Ψ s) := by
  have hshift : Measurable (fun q : (ℝ × ℝ) × ℝ => shifted (horocycle q.1.1 q.1.2) s q.2) := by
    simp only [shifted, horocycle_re, horocycle_im, Real.log_exp]
    fun_prop
  exact ((row_measurable hΦ).comp measurable_fst).mul
    ((by fun_prop : Measurable (fun q : (ℝ × ℝ) × ℝ => (Real.exp (q.1.2/2))⁻¹)).smul
      ((row_measurable hΨ).comp (hshift.prodMk (measurable_const.sub
        (measurable_snd.comp measurable_fst)))))

private theorem integrate_slice (Φ Ψ : ℝ → ℝ) (s : ℝ) (p : ℝ × ℝ) :
    (∫ x : ℝ, integrand Φ Ψ s (p,x)) = row Φ p * (g Ψ (s-p.2) : ℂ) := by
  let F : ℝ → ℂ := fun u => row Ψ (u,s-p.2)
  change (∫ x, row Φ p * ((Real.exp (p.2/2))⁻¹ • F (shifted (horocycle p.1 p.2) s x))) = _
  rw [integral_const_mul, integral_smul, integral_shifted, log_horocycle, smul_smul,
    inv_mul_cancel₀ (Real.exp_pos (p.2/2)).ne', one_smul]
  simp only [F, row, integral_complex_ofReal, g]

private theorem integrate_norm_slice (Φ Ψ : ℝ → ℝ) (s : ℝ) (p : ℝ × ℝ) :
    (∫ x : ℝ, ‖integrand Φ Ψ s (p,x)‖) =
      ‖row Φ p‖ * g (fun a => |Ψ a|) (s-p.2) := by
  let F : ℝ → ℝ := fun u => |Ψ (abelArgument u (s-p.2))|
  simp only [integrand, norm_mul, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (Real.exp_pos _)]
  have hrow (q : ℝ × ℝ) : ‖row Ψ q‖ = |Ψ (abelArgument q.1 q.2)| := by
    simp only [row, Complex.norm_real, Real.norm_eq_abs]
  simp only [hrow]
  change (∫ x : ℝ, ‖row Φ p‖ * ((Real.exp (p.2/2))⁻¹ *
    F (shifted (horocycle p.1 p.2) s x))) = _
  rw [integral_const_mul, integral_const_mul, integral_shifted, log_horocycle, smul_eq_mul,
    ← mul_assoc ((Real.exp (p.2/2))⁻¹), inv_mul_cancel₀ (Real.exp_pos (p.2/2)).ne', one_mul] <;> rfl

private theorem ae_sub_snd {P : ℝ → Prop} (h : ∀ᵐ t : ℝ ∂volume, P t) (s : ℝ) :
    ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod volume), P (s-p.2) :=
  Measure.quasiMeasurePreserving_snd.ae
    ((quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure ℝ) s).ae h)

private theorem integrable_slice (Φ Ψ : ℝ → ℝ) (s : ℝ) (p : ℝ × ℝ)
    (hp : Integrable (fun u : ℝ => row Ψ (u,s-p.2)) volume) :
    Integrable (fun x : ℝ => integrand Φ Ψ s (p,x)) volume := by
  let F : ℝ → ℂ := fun u => row Ψ (u,s-p.2)
  let z := horocycle p.1 p.2
  have hshift : Integrable (fun x : ℝ => F (shifted z s x)) volume :=
    integrable_shifted (F := F) hp z s
  have hscaled := hshift.const_mul (row Φ p * (((Real.exp (p.2/2))⁻¹ : ℝ) : ℂ))
  simpa only [integrand, Complex.real_smul, mul_assoc, F, z] using hscaled

private theorem integrable_norm_integral {Φ Ψ : ℝ → ℝ} {B : ℝ} (s : ℝ)
    (hm : AEStronglyMeasurable (integrand Φ Ψ s) (((volume : Measure ℝ).prod volume).prod volume))
    (hiΦ : Integrable (row Φ) ((volume : Measure ℝ).prod volume))
    (hB : ∀ᵐ t : ℝ ∂volume, g (fun a => |Ψ a|) t ≤ B) :
    Integrable (fun p : ℝ × ℝ => ∫ x : ℝ, ‖integrand Φ Ψ s (p,x)‖)
      ((volume : Measure ℝ).prod volume) := by
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => ∫ x : ℝ, ‖integrand Φ Ψ s (p,x)‖)
      ((volume : Measure ℝ).prod volume) :=
    hm.norm.integral_prod_right'
  refine (hiΦ.norm.mul_const B).mono' hmeas ?_
  filter_upwards [ae_sub_snd hB s] with p hp
  change ‖∫ x : ℝ, ‖integrand Φ Ψ s (p,x)‖‖ ≤ ‖row Φ p‖ * B
  have hnonneg : 0 ≤ ∫ x : ℝ, ‖integrand Φ Ψ s (p,x)‖ :=
    integral_nonneg fun _ => norm_nonneg _
  rw [Real.norm_of_nonneg hnonneg, integrate_norm_slice]
  exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)

private theorem integrand_integrable {Φ Ψ : ℝ → ℝ} (hΦ : Measurable Φ) (hΨ : Measurable Ψ)
    (hiΦ : Integrable (row Φ) ((volume : Measure ℝ).prod volume))
    (hiΨ : Integrable (row Ψ) ((volume : Measure ℝ).prod volume))
    {B : ℝ} (hB : ∀ᵐ t : ℝ ∂volume, g (fun a => |Ψ a|) t ≤ B) (s : ℝ) :
    Integrable (integrand Φ Ψ s) (((volume : Measure ℝ).prod volume).prod volume) := by
  have hm : AEStronglyMeasurable (integrand Φ Ψ s)
      (((volume : Measure ℝ).prod volume).prod volume) :=
    (integrand_measurable hΦ hΨ s).aestronglyMeasurable
  have hslices : ∀ᵐ t : ℝ ∂volume, Integrable (fun u : ℝ => row Ψ (u,t)) volume :=
    hiΨ.prod_left_ae
  exact (integrable_prod_iff hm).2
    ⟨(ae_sub_snd hslices s).mono (fun p hp => integrable_slice Φ Ψ s p hp),
      integrable_norm_integral s hm hiΦ hB⟩

private theorem coordinate_convolution (Φ Ψ : ℝ → ℝ) (s x : ℝ) :
    hyperbolicConvolution Φ Ψ (horocycle x s) =
      ∫ p : ℝ × ℝ, integrand Φ Ψ s (p,x) ∂((volume : Measure ℝ).prod volume) := by
  rw [← Measure.volume_eq_prod ℝ ℝ, hyperbolicConvolution, integral_horocycle_chart]
  apply integral_congr_ae
  filter_upwards with p
  simp only [radialKernel, argument_at_I]
  simp only [argument_horocycle, log_horocycle, integrand, row]
  rw [Complex.real_smul, Complex.real_smul]
  ring

/-- Compact support and native centre L² give the two individual row
integrals. An essential bound on the second absolute profile's line
transform gives absolute convergence on the product used in Fubini. -/
theorem horocycle_convolution {Φ Ψ : ℝ → ℝ} {R₁ R₂ B : ℝ}
    (hΦ : Measurable Φ) (hΨ : Measurable Ψ)
    (hcutΦ : ∀ t, R₁ < t → Φ (pointPairArg t) = 0)
    (hcutΨ : ∀ t, R₂ < t → Ψ (pointPairArg t) = 0)
    (hLpΦ : MemLp (fun z : ℍ => (Φ (pointPairArgument UpperHalfPlane.I z) : ℂ)) 2 volume)
    (hLpΨ : MemLp (fun z : ℍ => (Ψ (pointPairArgument UpperHalfPlane.I z) : ℂ)) 2 volume)
    (hB : ∀ᵐ t : ℝ ∂volume, g (fun a => |Ψ a|) t ≤ B) (s : ℝ) :
    horocycleTransform (hyperbolicConvolution Φ Ψ) s =
      (((∫ t : ℝ, g Φ t * g Ψ (s-t)) : ℝ) : ℂ) := by
  have hiΦ := row_integrable (Φ := Φ) (R := R₁) (fun z hz => by
    rw [← pointPairArg_dist, hcutΦ (dist UpperHalfPlane.I z) hz]) hLpΦ
  have hiΨ := row_integrable (Φ := Ψ) (R := R₂) (fun z hz => by
    rw [← pointPairArg_dist, hcutΨ (dist UpperHalfPlane.I z) hz]) hLpΨ
  have hi := integrand_integrable hΦ hΨ hiΦ hiΨ hB s
  have hs : Integrable (fun p : ℝ × ℝ => row Φ p * (g Ψ (s-p.2) : ℂ))
      ((volume : Measure ℝ).prod volume) := by
    simpa only [integrate_slice] using hi.integral_prod_left
  have hhorizontal (t : ℝ) :
      (∫ x : ℝ, row Φ (x,t) * (g Ψ (s-t) : ℂ)) = (g Φ t : ℂ) * (g Ψ (s-t) : ℂ) := by
    simp only [row, integral_mul_const, integral_complex_ofReal, g]
  calc
    _ = ∫ x : ℝ, ∫ p : ℝ × ℝ, integrand Φ Ψ s (p,x) ∂((volume : Measure ℝ).prod volume) := by
      simp only [horocycleTransform, coordinate_convolution]
    _ = ∫ p : ℝ × ℝ, (∫ x : ℝ, integrand Φ Ψ s (p,x)) ∂((volume : Measure ℝ).prod volume) :=
      (integral_integral_swap (f := fun p x => integrand Φ Ψ s (p, x)) hi).symm
    _ = ∫ p : ℝ × ℝ, row Φ p * (g Ψ (s-p.2) : ℂ) ∂((volume : Measure ℝ).prod volume) := by
      simp_rw [integrate_slice]
    _ = ∫ t : ℝ, ∫ x : ℝ, row Φ (x,t) * (g Ψ (s-t) : ℂ) := integral_prod_symm _ hs
    _ = _ := by simp_rw [hhorizontal, ← Complex.ofReal_mul, integral_complex_ofReal]

end Bolza.SpectralTrace.ConvolutionLineTestHorocycle
