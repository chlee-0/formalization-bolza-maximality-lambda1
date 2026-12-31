/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SphericalTransformData
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

noncomputable section

open MeasureTheory Set
open scoped FourierTransform
open Bolza.SpectralTrace.SphericalTransformData

namespace Bolza.SpectralTrace.SphericalTransformFourier

private theorem abelArgument_nonneg (u t : ℝ) : 0 ≤ abelArgument u t := by
  unfold abelArgument
  linarith [sq_nonneg u, Real.one_le_cosh t]

private theorem support_rectangle {Φ : ℝ → ℝ} (hΦ : HasCompactSupport Φ) :
    ∃ A : ℝ, ∀ u t : ℝ, Φ (abelArgument u t) ≠ 0 →
      u ∈ Icc (-A) A ∧ t ∈ Icc (-A) A := by
  obtain ⟨R, hR⟩ := hΦ.isCompact.isBounded.exists_norm_le
  refine ⟨R + 1, fun u t hn => ?_⟩
  have harg : abelArgument u t ≤ R := by
    have ha := hR _ (subset_closure (show abelArgument u t ∈ Function.support Φ from hn))
    simpa only [Real.norm_eq_abs, abs_of_nonneg (abelArgument_nonneg u t)] using ha
  have hu : u ^ 2 ≤ R := by
    unfold abelArgument at harg
    linarith [Real.one_le_cosh t]
  have hR₀ : 0 ≤ R := (sq_nonneg u).trans hu
  have ht : |t| ≤ R + 1 := by
    have hcosh := Real.cosh_eq |t|
    rw [Real.cosh_abs] at hcosh
    unfold abelArgument at harg
    linarith [Real.add_one_le_exp |t|, Real.exp_pos (-|t|), sq_nonneg u]
  exact ⟨⟨by nlinarith [sq_nonneg (u + 1)], by nlinarith [sq_nonneg (u - 1)]⟩, abs_le.mp ht⟩

private theorem abelKernel_continuous {Φ : ℝ → ℝ} (hΦ : Continuous Φ) :
    Continuous (fun p : ℝ × ℝ => Φ (abelArgument p.1 p.2)) := by
  unfold abelArgument
  exact hΦ.comp (by fun_prop)

private theorem abelKernel_compactSupport {Φ : ℝ → ℝ} (hΦ : HasCompactSupport Φ) :
    HasCompactSupport (fun p : ℝ × ℝ => Φ (abelArgument p.1 p.2)) := by
  obtain ⟨A, hA⟩ := support_rectangle hΦ
  refine HasCompactSupport.intro
    ((isCompact_Icc (a := -A) (b := A)).prod (isCompact_Icc (a := -A) (b := A))) ?_
  intro p hp
  by_contra hn
  exact hp (hA p.1 p.2 hn)

/-- Every horizontal integral defining the orbital function is absolutely integrable. -/
theorem abel_slice_integrable {Φ : ℝ → ℝ} (hc : Continuous Φ) (hs : HasCompactSupport Φ) (t : ℝ) :
    Integrable (fun u : ℝ => Φ (abelArgument u t)) := by
  obtain ⟨A, hA⟩ := support_rectangle hs
  have hcont := (abelKernel_continuous hc).comp
    (continuous_id.prodMk (continuous_const (y := t)))
  refine hcont.integrable_of_hasCompactSupport (HasCompactSupport.intro
    (isCompact_Icc (a := -A) (b := A)) ?_)
  intro u hu
  by_contra hn
  exact hu (hA u t hn).1

/-- The real orbital function is integrable in the length coordinate. -/
theorem g_integrable {Φ : ℝ → ℝ} (hc : Continuous Φ) (hs : HasCompactSupport Φ) :
    Integrable (g Φ) := by
  have hi : Integrable (fun p : ℝ × ℝ => Φ (abelArgument p.1 p.2))
      ((volume : Measure ℝ).prod volume) :=
    (abelKernel_continuous hc).integrable_of_hasCompactSupport (abelKernel_compactSupport hs)
  exact hi.integral_prod_right

theorem g_even (Φ : ℝ → ℝ) : Function.Even (g Φ) := by
  intro t
  simp only [g, abelArgument, Real.cosh_neg]

theorem transformedIntegrand_integrable {Φ : ℝ → ℝ} (hc : Continuous Φ)
    (hs : HasCompactSupport Φ) (r : ℂ) : Integrable (transformedIntegrand Φ r) := by
  have hkernel : Continuous (fun p : ℝ × ℝ => (Φ (abelArgument p.1 p.2) : ℂ)) :=
    Complex.continuous_ofReal.comp (abelKernel_continuous hc)
  have hphase : Continuous (fun p : ℝ × ℝ => phase r p.2) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
  refine (hkernel.mul hphase).integrable_of_hasCompactSupport ?_
  have hs' : HasCompactSupport (fun p : ℝ × ℝ => (Φ (abelArgument p.1 p.2) : ℂ)) := by
    apply (abelKernel_compactSupport hs).mono
    intro p hp
    change (Φ (abelArgument p.1 p.2) : ℂ) ≠ 0 at hp
    exact Complex.ofReal_ne_zero.mp hp
  exact hs'.mul_right

private theorem integrate_horizontal (Φ : ℝ → ℝ) (r : ℂ) (t : ℝ) :
    (∫ u : ℝ, transformedIntegrand Φ r (u, t)) = (g Φ t : ℂ) * phase r t := by
  simp only [transformedIntegrand, integral_mul_const, integral_complex_ofReal, g]

/-- The Fourier integrand is integrable also for complex spectral parameters. -/
theorem phase_mul_g_integrable {Φ : ℝ → ℝ} (hc : Continuous Φ) (hs : HasCompactSupport Φ)
    (r : ℂ) : Integrable (fun t : ℝ => (g Φ t : ℂ) * phase r t) := by
  have hi : Integrable (transformedIntegrand Φ r) ((volume : Measure ℝ).prod volume) :=
    transformedIntegrand_integrable hc hs r
  simpa only [integrate_horizontal] using hi.integral_prod_right

/-- Fubini yields Hejhal's positive-sign Fourier integral of the orbital function. -/
theorem integral_transformedIntegrand_of_integrable {Φ : ℝ → ℝ} {r : ℂ}
    (hi : Integrable (transformedIntegrand Φ r) ((volume : Measure ℝ).prod volume)) :
    (∫ p : ℝ × ℝ, transformedIntegrand Φ r p) = h Φ r := by
  calc
    _ = ∫ t : ℝ, ∫ u : ℝ, transformedIntegrand Φ r (u, t) := integral_prod_symm _ hi
    _ = _ := by simp only [integrate_horizontal, h]

/-- The continuous compactly supported profile supplies the integrability premise. -/
theorem integral_transformedIntegrand {Φ : ℝ → ℝ} (hc : Continuous Φ)
    (hs : HasCompactSupport Φ) (r : ℂ) :
    (∫ p : ℝ × ℝ, transformedIntegrand Φ r p) = h Φ r :=
  integral_transformedIntegrand_of_integrable (transformedIntegrand_integrable hc hs r)

/-- Evenness of the Abel transform gives the negative-sign Fourier convention. -/
theorem h_eq_integral_neg_phase (Φ : ℝ → ℝ) (r : ℂ) :
    h Φ r = ∫ t : ℝ, (g Φ t : ℂ) * phase (-r) t := by
  let f : ℝ → ℂ := fun t => (g Φ t : ℂ) * phase r t
  have hreflect : (∫ t : ℝ, f (-t)) = ∫ t : ℝ, f t := by
    simpa using Measure.integral_comp_mul_left f (-1)
  calc
    h Φ r = ∫ t : ℝ, f (-t) := hreflect.symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun t => by
      simp only [f, g_even Φ t, phase, Complex.ofReal_neg, mul_neg, neg_mul])

/-- For real `r`, Mathlib's Fourier frequency is `r / (2π)`. -/
theorem h_eq_fourier (Φ : ℝ → ℝ) (r : ℝ) :
    h Φ (r : ℂ) = 𝓕 (fun t : ℝ => (g Φ t : ℂ)) (r / (2 * Real.pi)) := by
  rw [h_eq_integral_neg_phase, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have hfrequency : -2 * Real.pi * t * (r / (2 * Real.pi)) = -(t * r) := by
    field_simp [Real.pi_ne_zero] <;> ring
  have hphase : Complex.I * (-(r : ℂ)) * (t : ℂ) =
      ((-(t * r) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  dsimp only
  rw [hfrequency, phase, hphase, smul_eq_mul]
  exact mul_comm _ _

end Bolza.SpectralTrace.SphericalTransformFourier
