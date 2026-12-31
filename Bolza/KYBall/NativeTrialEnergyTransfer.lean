/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeTrialMassTransfer
import Bolza.KYBall.BoundCertificate.NativeVariation

/-! Transfer the weighted KY energy row using the native full-H¹ gradient. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.NativeTrialEnergyTransfer

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open scoped BigOperators ENNReal
open BoundCertificate.NativeVariation (coefficient column)
open NativeDiskTransfer (nativeL2)
open NativeTrialMassTransfer (weight_memLp weighted_sq_diff_bound)

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "H" => Reference.H1 G A
local notation "E" => Reference.energy G A

/-- The trial version of `Inputs.D`, using the canonical native weak gradient. -/
def trialEnergy (t : Fin 3 → H) : ℝ :=
  (2 / 3) * ∫ p, Inputs.S G p *
    ∑ i, 4 * ‖coefficient (G := G) (A := A) (t i) p‖ ^ 2 ∂μ

private theorem norm_difference_bound (a b : Space → ℂ)
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    nativeL2 G (fun p => ‖a p‖ - ‖b p‖) ≤ nativeL2 G (fun p => ‖a p - b p‖) := by
  unfold nativeL2
  apply Real.sqrt_le_sqrt
  apply integral_mono_ae (ha.norm.sub hb.norm).integrable_sq (ha.sub hb).norm.integrable_sq
  refine ae_of_all _ fun p => sq_le_sq.mpr ?_
  change |‖a p‖ - ‖b p‖| ≤ |‖a p - b p‖|
  rw [abs_of_nonneg (norm_nonneg _)]
  exact abs_norm_sub_norm_le _ _

private theorem sqrt_energy (a : Space → ℂ) :
    √(GradientForm.energy μ a) = 2 * nativeL2 G (fun p => ‖a p‖) := by
  change √(4 * ∫ p, ‖a p‖ ^ 2 ∂μ) = 2 * √(∫ p, ‖a p‖ ^ 2 ∂μ)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

private theorem gradPair_self (f : Space → ℝ) (p : Space) :
    Inputs.gradPair G f f p = 4 * ‖Reference.gradient G f p‖ ^ 2 := by
  unfold Inputs.gradPair
  rw [Complex.sq_norm]
  change 4 * (Reference.gradient G f p * (starRingEnd ℂ) (Reference.gradient G f p)).re = _
  rw [Complex.mul_conj, Complex.ofReal_re]

/-- The energy cost depends on the Dirichlet norms of the columns and their
differences. The two rows use the same weight and the same volume. -/
theorem energy_error (P : Inputs.Frame G A) (t : Fin 3 → H) {K : ℝ}
    (hK₀ : 0 ≤ K) (hK : ∀ᵐ p ∂μ, Inputs.S G p ≤ K) :
    |Inputs.D P - trialEnergy G A t| ≤
      (2 * K / 3) * ∑ i, (√(E (column P i) (column P i)) + √(E (t i) (t i))) *
        √(E (column P i - t i) (column P i - t i)) := by
  obtain ⟨L, hL, hRaw, hE, _, _, _, hSmooth, _⟩ := T3NativeFullEnergy.admission G A
  have hEnergy (u : H) : GradientForm.energy μ (L u) = E u u := hE u
  obtain ⟨hw, hNorm⟩ := weight_memLp G hK
  let row (u : H) := ∫ p, Inputs.S G p * ‖L u p‖ ^ 2 ∂μ
  have hRow (u : Fin 3 → H) :
      (∫ p, Inputs.S G p * ∑ i, 4 * ‖L (u i) p‖ ^ 2 ∂μ) = 4 * ∑ i, row (u i) := by
    simp only [← Finset.mul_sum]
    rw [show (fun p => Inputs.S G p * (4 * ∑ i, ‖L (u i) p‖ ^ 2)) =
        (fun p => 4 * ∑ i, Inputs.S G p * ‖L (u i) p‖ ^ 2) by
      funext p
      rw [mul_left_comm, Finset.mul_sum]]
    have hIntegrable (i : Fin 3) : Integrable (fun p => Inputs.S G p * ‖L (u i) p‖ ^ 2) μ :=
      (hL (u i)).norm.integrable_sq.mul_of_top_right hw
    have hSum : (∫ p, ∑ i, Inputs.S G p * ‖L (u i) p‖ ^ 2 ∂μ) = ∑ i, row (u i) :=
      integral_finsetSum Finset.univ fun i _ => hIntegrable i
    rw [integral_const_mul, hSum]
  have hFrame : Inputs.D P = (2 / 3) * (4 * ∑ i, row (column P i)) := by
    unfold Inputs.D Inputs.gradSquare
    congr 1
    rw [← hRow]
    apply integral_congr_ae
    have hColumn (i : Fin 3) : L (column P i) =ᵐ[μ] Reference.gradient G (P.phi i) :=
      hSmooth (P.phi i) (P.smooth i)
    filter_upwards [ae_all_iff.mpr hColumn] with p hp
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [gradPair_self G, hp i]
  have hTrial : trialEnergy G A t = (2 / 3) * (4 * ∑ i, row (t i)) := by
    unfold trialEnergy
    congr 1
    rw [← hRow]
    apply integral_congr_ae
    have hColumn (i : Fin 3) : L (t i) =ᵐ[μ] coefficient (G := G) (A := A) (t i) :=
      hRaw (t i)
    filter_upwards [ae_all_iff.mpr hColumn] with p hp
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hp i]
  have hPair (u v : H) : |row u - row v| ≤
      (K / 4) * (√(E u u) + √(E v v)) * √(E (u - v) (u - v)) := by
    have h := weighted_sq_diff_bound G hw hNorm (hL u).norm (hL v).norm
    have hDiff := norm_difference_bound G (L u) (L v) (hL u) (hL v)
    have huv : nativeL2 G (fun p => ‖L u p - L v p‖) =
        nativeL2 G (fun p => ‖L (u - v) p‖) := by
      simp only [map_sub, Pi.sub_apply]
    rw [huv] at hDiff
    have h' := h.trans (mul_le_mul_of_nonneg_left hDiff
      (mul_nonneg hK₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))
    rw [← hEnergy u, ← hEnergy v, ← hEnergy (u - v), sqrt_energy G, sqrt_energy G, sqrt_energy G]
    exact h'.trans_eq (by ring)
  rw [hFrame, hTrial, ← mul_sub, ← mul_sub, abs_mul, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
    ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)) (by norm_num)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hPair (column P i) (t i))
      (by norm_num)) (by norm_num)).trans_eq ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

end Bolza.KYBall.NativeTrialEnergyTransfer

#print axioms Bolza.KYBall.NativeTrialEnergyTransfer.energy_error
