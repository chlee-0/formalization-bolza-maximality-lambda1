/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.IntegralAlternating
import Bolza.KYBall.AreaResponseDirections
import Bolza.KYBall.IntegralRegularity
import Bolza.KYBall.EnergyIntegrability

noncomputable section

namespace Bolza.KYBall.IntegralAlternatingWeight

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open IntegralMixedTransport IntegralRegularity EnergySymmetry AreaResponseVariancePointwise
open scoped BigOperators ComplexConjugate

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G

def mixedAt (a b : ℂ) : ℝ := 2 * (a * conj (Complex.I * b)).re

def coefficient (G : Geometry) (i j : Fin 3) (p : Space) : ℝ :=
  mixedAt (Inputs.mu G i p) (Inputs.mu G j p)

theorem wMinus_eq (G : Geometry) (x y : Budgets.Triple) (p : Space) :
    wMinus G x y p = ∑ i, ∑ j, (x i * y j) * coefficient G i j p := by
  simp only [wMinus, wPlus, Surface.w, EnergySymmetry.ν, AreaResponseDirections.native_expansion]
  simp only [combine, Pi.zero_apply, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero,
    mul_zero, add_zero, zero_add, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Fin.sum_univ_three, coefficient, mixedAt, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem coefficient_alt (G : Geometry) (i j : Fin 3) (p : Space) :
    coefficient G j i p = -coefficient G i j p := by
  simp only [coefficient, mixedAt, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem coefficient_integrable_mul (P : Inputs.Frame G A) (inp : Inputs.Bounds P)
    (i j : Fin 3) {f : Space → ℝ} (hf : Integrable f μ) :
    Integrable (fun p => coefficient G i j p * f p) μ := by
  have hm : Measurable (coefficient G i j) :=
    measurable_const.mul <| Complex.continuous_re.measurable.comp <|
      (mu_measurable G i).mul (Complex.continuous_conj.measurable.comp
        (measurable_const.mul (mu_measurable G j)))
  apply EnergyIntegrability.bounded_mul hf hm.aestronglyMeasurable (K := 2)
  filter_upwards [mu_bound P inp i, mu_bound P inp j] with p hi hj
  rw [coefficient, mixedAt, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 2)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj, norm_mul, Complex.norm_I, one_mul]
  calc
    ‖Inputs.mu G i p‖ * ‖Inputs.mu G j p‖ ≤ 1 * ‖Inputs.mu G j p‖ :=
      mul_le_mul_of_nonneg_right hi (norm_nonneg _)
    _ ≤ 1 := by simpa only [one_mul] using hj

private theorem mixedAt_phase (a b c : ℂ) (hc : Complex.normSq c = 1) :
    mixedAt (a * conj c ^ 2) (b * conj c ^ 2) = mixedAt a b := by
  unfold mixedAt
  rw [← mul_assoc, FormPullback.phase_wp _ _ _ hc]

private theorem coefficient_pull (ch : FormPullback.Change μ) (g : Rotation)
    (hAnti : ch.anti = false)
    (hB : ∀ i, ch.beltrami (Inputs.mu G i) =ᵐ[μ]
      g.directionSign i • Inputs.mu G (g.perm i)) (i j : Fin 3) :
    ∀ᵐ p ∂μ, coefficient G i j (ch.map p) =
      (g.directionSign i * g.directionSign j) * coefficient G (g.perm i) (g.perm j) p := by
  filter_upwards [ch.unit, hB i, hB j] with p hu hi hj
  change ch.beltrami (Inputs.mu G i) p = (g.directionSign i : ℝ) • Inputs.mu G (g.perm i) p at hi
  change ch.beltrami (Inputs.mu G j) p = (g.directionSign j : ℝ) • Inputs.mu G (g.perm j) p at hj
  simp only [FormPullback.Change.beltrami, hAnti, FormPullback.twist, Bool.false_eq_true,
    if_false] at hi hj
  simp only [coefficient]
  rw [← mixedAt_phase _ _ _ hu, hi, hj]
  simp only [mixedAt, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]
  ring

/-- The native integral in KY. The third factor is supplied by its three
coordinate coefficients, with the signed pullback and integrability of each. -/
theorem integral_zero (P : Inputs.Frame G A) (inp : Inputs.Bounds P)
    (F : Fin 3 → Space → ℝ) (hF : ∀ i, Integrable (F i) μ)
    (hCov : ∀ g : Rotation, ∃ ch : FormPullback.Change μ,
      ch.anti = false ∧
      (∀ i, ch.beltrami (Inputs.mu G i) =ᵐ[μ] g.directionSign i • Inputs.mu G (g.perm i)) ∧
      ∀ k, ∀ᵐ p ∂μ, F k (ch.map p) = g.directionSign k * F (g.perm k) p)
    (x y z : Budgets.Triple) :
    (∫ p, wMinus G x y p * (∑ k, z k * F k p) ∂μ) = 0 := by
  let C (i j k : Fin 3) := ∫ p, coefficient G i j p * F k p ∂μ
  have hAlt (i j k : Fin 3) : C j i k = -C i j k := by
    dsimp only [C]
    rw [← integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      change coefficient G j i p * F k p = -(coefficient G i j p * F k p)
      rw [coefficient_alt G i j p, neg_mul]
  have hRot (g : Rotation) (i j k : Fin 3) :
      C i j k = g.directionSign i * g.directionSign j * g.directionSign k *
        C (g.perm i) (g.perm j) (g.perm k) := by
    obtain ⟨ch, hAnti, hB, hPull⟩ := hCov g
    dsimp only [C]
    rw [← integral_const_mul]
    refine (ch.preserving.integral_comp' (fun p => coefficient G i j p * F k p)).symm.trans ?_
    apply integral_congr_ae
    filter_upwards [coefficient_pull ch g hAnti hB i j, hPull k] with p hw hf
    change coefficient G i j (ch.map p) * F k (ch.map p) = _
    rw [hw, hf]
    ring
  have hz (i j k : Fin 3) : C i j k = 0 :=
    IntegralAlternating.coefficients_zero C hAlt hRot i j k
  simp_rw [wMinus_eq]
  rw [IntegralAlternating.integral_expansion _ _
    (fun i j k => coefficient_integrable_mul P inp i j (hF k))]
  change (∑ i, ∑ j, ∑ k, (x i * y j * z k) * C i j k) = 0
  simp only [hz, mul_zero, Finset.sum_const_zero]

end Bolza.KYBall.IntegralAlternatingWeight
