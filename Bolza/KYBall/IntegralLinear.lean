/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.IntegralRegularity
import Bolza.KYBall.JoinEnergyWeightParity
import Bolza.KYBall.EnergyIntegrability

noncomputable section

namespace Bolza.KYBall.IntegralLinear

open GluedCurve MeasureTheory WPNativeBolzaEvaluation EnergyIntegral EnergySymmetry
open scoped BigOperators ComplexConjugate

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}
local notation "μ" => BolzaSpectralInput.nativeVolume G

private theorem axis_integrable (P : Inputs.Frame G A) (inp : Inputs.Bounds P)
    (k : Fin 3) {a : Space → ℂ} (ha : MemLp a 2 μ) (c : ℂ) (hc : ‖c‖ = 1) :
    Integrable (fun p => lin (c * Inputs.mu G k p) (a p) (a p)) μ := by
  have hm := IntegralRegularity.mu_measurable G k
  have hmeas : Measurable (fun p => c * Inputs.mu G k p) := measurable_const.mul hm
  refine lin_integrable (k := 1) hmeas.aestronglyMeasurable ?_ ha ha
  filter_upwards [IntegralRegularity.mu_bound P inp k] with p hp
  simpa only [norm_mul, hc, one_mul] using hp

private theorem axis_zero (ch : FormPullback.Change μ) (hanti : ch.anti = false)
    (w : Space → ℝ) (a n : Space → ℂ) (s : ℝ) (hs : s ^ 2 = 1)
    (hw : (fun p => w (ch.map p)) =ᵐ[μ] w)
    (ha : ch.covector a =ᵐ[μ] s • a) (hn : ch.beltrami n =ᵐ[μ] -n) (c : ℂ) :
    (∫ p, w p * lin (c * n p) (a p) (a p) ∂μ) = 0 := by
  apply NativeMixedCancellation.integral_weighted_odd ch w _ hw
  filter_upwards [ha, hn, ch.unit] with p hap hnp hp
  have hna : n (ch.map p) * conj (ch.phase p) ^ 2 = -n p := by
    simpa only [FormPullback.Change.beltrami, hanti, FormPullback.twist, Pi.neg_apply,
      Bool.false_eq_true, if_false] using hnp
  have haa : a (ch.map p) * ch.phase p = (s : ℂ) * a p := by
    simpa only [FormPullback.Change.covector, hanti, FormPullback.twist, Pi.smul_apply,
      Bool.false_eq_true, if_false, Complex.real_smul] using hap
  have hs' : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have h := FormPullback.phase_variation (ch.phase p) (n (ch.map p))
    (a (ch.map p)) (a (ch.map p)) hp
  have h' : n (ch.map p) * a (ch.map p) * a (ch.map p) = -(n p * a p * a p) := by
    rw [← h, hna, haa]
    linear_combination -(n p * a p * a p) * hs'
  have hprod : c * n (ch.map p) * a (ch.map p) * a (ch.map p) =
      -(c * n p * a p * a p) := by linear_combination c * h'
  simp only [lin, hprod, Complex.neg_re]
  ring

private theorem split_lin (x y : Budgets.Triple) (p : Space) (a : ℂ) :
    lin (ν G x y p) a a = ∑ k : Fin 3,
      (x k * lin (Inputs.mu G k p) a a + y k * lin (Complex.I * Inputs.mu G k p) a a) := by
  change lin (T3NativeFullEnergy.nativeMu G x y p) a a = _
  rw [AreaResponseDirections.native_expansion G x y p]
  simp only [AreaResponseVariancePointwise.combine, Fin.sum_univ_three, lin,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Half-turn characters cancel each axis of a diagonal linear-gradient integral. -/
theorem weighted_diagonal_zero (P : Inputs.Frame G A) (inp : Inputs.Bounds P)
    (x y : Budgets.Triple) (w : Space → ℝ) (a : Space → ℂ) (ha : MemLp a 2 μ)
    (hw : AEStronglyMeasurable w μ) {K : ℝ} (hK : ∀ᵐ p ∂μ, ‖w p‖ ≤ K)
    (hflip : ∀ k, ∃ (ch : FormPullback.Change μ) (s : ℝ), ch.anti = false ∧ s ^ 2 = 1 ∧
      (fun p => w (ch.map p)) =ᵐ[μ] w ∧ ch.covector a =ᵐ[μ] s • a ∧
      ch.beltrami (Inputs.mu G k) =ᵐ[μ] -(Inputs.mu G k)) :
    Integrable (fun p => w p * lin (ν G x y p) (a p) (a p)) μ ∧
      (∫ p, w p * lin (ν G x y p) (a p) (a p) ∂μ) = 0 := by
  let f (k : Fin 3) (p : Space) := w p * lin (Inputs.mu G k p) (a p) (a p)
  let g (k : Fin 3) (p : Space) := w p * lin (Complex.I * Inputs.mu G k p) (a p) (a p)
  have hf (k) : Integrable (f k) μ := EnergyIntegrability.bounded_mul
    (by simpa only [one_mul] using axis_integrable P inp k ha 1 (by simp)) hw hK
  have hg (k) : Integrable (g k) μ := EnergyIntegrability.bounded_mul
    (axis_integrable P inp k ha Complex.I Complex.norm_I) hw hK
  have hz (k) : (∫ p, f k p ∂μ) = 0 ∧ (∫ p, g k p ∂μ) = 0 := by
    obtain ⟨ch, s, hanti, hs, hw', ha', hn⟩ := hflip k
    exact ⟨by simpa only [one_mul] using axis_zero ch hanti w a _ s hs hw' ha' hn 1,
      axis_zero ch hanti w a _ s hs hw' ha' hn Complex.I⟩
  have he : (fun p => w p * lin (ν G x y p) (a p) (a p)) =
      fun p => ∑ k : Fin 3, (x k * f k p + y k * g k p) := by
    funext p
    rw [split_lin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by dsimp only [f, g]; ring
  have hI (k : Fin 3) : Integrable (fun p => x k * f k p + y k * g k p) μ :=
    ((hf k).const_mul _).add ((hg k).const_mul _)
  rw [he]
  refine ⟨integrable_finsetSum _ (fun k _ => hI k), ?_⟩
  rw [integral_finsetSum _ (fun k _ => hI k)]
  apply Finset.sum_eq_zero
  intro k _
  rw [integral_add ((hf k).const_mul _) ((hg k).const_mul _),
    integral_const_mul, integral_const_mul, (hz k).1, (hz k).2, mul_zero, mul_zero, add_zero]

end Bolza.KYBall.IntegralLinear
