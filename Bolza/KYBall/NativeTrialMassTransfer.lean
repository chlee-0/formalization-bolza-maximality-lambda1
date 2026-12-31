/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.MassIntegral
import Bolza.KYBall.ResidualUniformError
import Bolza.KYBall.IntegralRegularity

/-! Transfer the KY weighted mass row on the actual Bolza volume. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.NativeTrialMassTransfer

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open scoped BigOperators ENNReal
open ResidualUniformError (diskL2_eq_norm)
open NativeDiskTransfer (nativeL2)

variable (G : Geometry)

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "s₂" => (nativeL2 G)

private theorem weighted_pair_bound {w f g : Space → ℝ} {K : ℝ}
    (hw : MemLp w ∞ μ) (hK : ∀ᵐ p ∂μ, ‖w p‖ ≤ K) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ p, (w p * f p) * g p ∂μ| ≤ K * s₂ f * s₂ g := by
  have hProd : MemLp (fun p => w p * f p) 2 μ := hw.fun_mul hf
  have hNorm : ‖hProd.toLp (fun p => w p * f p)‖ ≤ K * ‖hf.toLp f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul (g := hf.toLp f)
    filter_upwards [hProd.coeFn_toLp, hf.coeFn_toLp, hK] with p hp hfp hkp
    rw [hp, hfp, norm_mul]
    exact mul_le_mul_of_nonneg_right hkp (norm_nonneg _)
  have hSize : s₂ (fun p => w p * f p) ≤ K * s₂ f := by
    simpa only [diskL2_eq_norm G _ hProd, diskL2_eq_norm G _ hf] using hNorm
  exact (MassIntegral.abs_integral_mul_le hProd hg).trans
    (mul_le_mul_of_nonneg_right hSize (Real.sqrt_nonneg _))

theorem weighted_sq_diff_bound {w f g : Space → ℝ} {K : ℝ}
    (hw : MemLp w ∞ μ) (hK : ∀ᵐ p ∂μ, ‖w p‖ ≤ K) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |(∫ p, w p * f p ^ 2 ∂μ) - (∫ p, w p * g p ^ 2 ∂μ)| ≤
      K * (s₂ f + s₂ g) * s₂ (fun p => f p - g p) := by
  have h1 : Integrable (fun p => w p * f p ^ 2) μ := hf.integrable_sq.mul_of_top_right hw
  have h2 : Integrable (fun p => w p * g p ^ 2) μ := hg.integrable_sq.mul_of_top_right hw
  have hDel : MemLp (fun p => f p - g p) 2 μ := hf.sub hg
  have hwf : MemLp (fun p => w p * f p) 2 μ := hw.fun_mul hf
  have hwg : MemLp (fun p => w p * g p) 2 μ := hw.fun_mul hg
  have hdf : Integrable (fun p => (w p * f p) * (f p - g p)) μ :=
    hwf.integrable_mul hDel
  have hdg : Integrable (fun p => (w p * g p) * (f p - g p)) μ :=
    hwg.integrable_mul hDel
  rw [← integral_sub h1 h2]
  rw [integral_congr_ae (ae_of_all _ fun p => show
    w p * f p ^ 2 - w p * g p ^ 2 =
      (w p * f p) * (f p - g p) + (w p * g p) * (f p - g p) by ring)]
  rw [integral_add hdf hdg]
  refine (abs_add_le _ _).trans ?_
  calc
    _ ≤ K * s₂ f * s₂ (fun p => f p - g p) + K * s₂ g * s₂ (fun p => f p - g p) :=
      add_le_add (weighted_pair_bound G hw hK hf (hf.sub hg))
        (weighted_pair_bound G hw hK hg (hf.sub hg))
    _ = _ := by ring

theorem weight_memLp {K : ℝ} (hK : ∀ᵐ p ∂μ, Inputs.S G p ≤ K) :
    MemLp (Inputs.S G) ∞ μ ∧ (∀ᵐ p ∂μ, ‖Inputs.S G p‖ ≤ K) := by
  let w := Inputs.S G
  have hw : AEStronglyMeasurable w μ := by
    have hm : Measurable (Inputs.S G) := by
      unfold Inputs.S
      exact Finset.measurable_sum _ fun i _ => (IntegralRegularity.mu_measurable G i).norm.pow_const 2
    exact hm.aestronglyMeasurable
  have hNorm : ∀ᵐ p ∂μ, ‖w p‖ ≤ K := by
    filter_upwards [hK] with p hp
    have hpos : 0 ≤ w p := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rwa [Real.norm_of_nonneg hpos]
  exact ⟨memLp_top_of_bound hw K hNorm, hNorm⟩

/-- The raw weighted trial mass uses the native Beltrami cap and the same
ordered columns as the signed frame. -/
def trialMass (t : Fin 3 → Space → ℝ) : ℝ :=
  (1 / 3) * ∫ p, Inputs.S G p * ∑ i, t i p ^ 2 ∂μ

/-- The trial row has a certified transfer cost once its columns and their
errors are measured on the native volume. -/
theorem mass_error {A : ThinPartAmbientL2.Cover G.group G.disjoint}
    (P : Inputs.Frame G A) (t : Fin 3 → Space → ℝ) {K : ℝ}
    (hK : ∀ᵐ p ∂μ, Inputs.S G p ≤ K)
    (hP : ∀ i, MemLp (P.phi i) 2 μ) (ht : ∀ i, MemLp (t i) 2 μ) :
    |Inputs.J P - trialMass G t| ≤
      (K / 3) * ∑ i, (Inputs.l2 G (P.phi i) + Inputs.l2 G (t i)) *
        Inputs.l2 G (fun p => P.phi i p - t i p) := by
  let w := Inputs.S G
  obtain ⟨hTop, hNorm⟩ := weight_memLp G hK
  have hRow (f : Fin 3 → Space → ℝ) (hf : ∀ i, MemLp (f i) 2 μ) :
      (∫ p, w p * ∑ i, f i p ^ 2 ∂μ) = ∑ i, ∫ p, w p * f i p ^ 2 ∂μ := by
    simp only [Finset.mul_sum]
    exact integral_finsetSum _ fun i _ => (hf i).integrable_sq.mul_of_top_right hTop
  change |(1 / 3) * (∫ p, w p * ∑ i, P.phi i p ^ 2 ∂μ) -
    (1 / 3) * (∫ p, w p * ∑ i, t i p ^ 2 ∂μ)| ≤ _
  rw [hRow _ hP, hRow _ ht, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3),
    ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)).trans ?_
  calc
    _ ≤ (1 / 3) * ∑ i, K * (s₂ (P.phi i) + s₂ (t i)) * s₂ (fun p => P.phi i p - t i p) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        weighted_sq_diff_bound G hTop hNorm (hP i) (ht i)) (by norm_num)
    _ = _ := by
      change (1 / 3) * (∑ i, K * (s₂ (P.phi i) + s₂ (t i)) *
          s₂ (fun p => P.phi i p - t i p)) =
        (K / 3) * ∑ i, (s₂ (P.phi i) + s₂ (t i)) * s₂ (fun p => P.phi i p - t i p)
      simp only [mul_assoc, ← Finset.mul_sum]
      ring

end Bolza.KYBall.NativeTrialMassTransfer

#print axioms Bolza.KYBall.NativeTrialMassTransfer.mass_error
