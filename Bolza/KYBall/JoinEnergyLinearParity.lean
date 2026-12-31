/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.JoinEnergyCovectors
import Bolza.KYBall.JoinEnergyWeightParity

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.JoinEnergyLinearParity

open GluedCurve MeasureTheory WPNativeBolzaEvaluation EnergySymmetry EnergyIntegral
open scoped BigOperators ComplexConjugate

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "U" => GeneratorTransport.sourceSelected MeasurableFrame.canonicalCover G.rho

private def pull (ch : FormPullback.Change μ) : (Space → ℂ) →ₗ[ℝ] (Space → ℂ) where
  toFun := ch.beltrami
  map_add' f g := by
    funext p
    simp only [FormPullback.Change.beltrami, Pi.add_apply]
    cases ch.anti <;> simp [FormPullback.twist, add_mul]
  map_smul' r f := by
    change ch.beltrami (r • f) = r • ch.beltrami f
    rw [← CharacterPremiseLaws.smul_ofReal r f, ChangeComp.beltrami_smul,
      CharacterPremiseLaws.smul_ofReal]

private theorem pure_pull (ch : FormPullback.Change μ)
    (hu : ∀ i, ch.beltrami (U i) = -U i)
    (hv : ∀ i, ch.beltrami (Complex.I • U i) = Complex.I • U i)
    (x y : Budgets.Triple) :
    ch.beltrami (ν G x 0) = -(ν G x 0) ∧ ch.beltrami (ν G 0 y) = ν G 0 y := by
  let L := pull ch
  have hU (i : Fin 3) : L (U i) = -U i := hu i
  have hV (i : Fin 3) : L (Complex.I • U i) = Complex.I • U i := hv i
  constructor
  · change L (T3NativeFullEnergy.nativeMu G x 0) = -(T3NativeFullEnergy.nativeMu G x 0)
    rw [NativeSplittingUngated.nativeMu_decomposition]
    simp only [map_zero, Pi.smul_apply, Pi.zero_apply, smul_zero, zero_smul, Finset.sum_const_zero, add_zero,
      map_sum, map_smul, hU, smul_neg, Finset.sum_neg_distrib]
  · change L (T3NativeFullEnergy.nativeMu G 0 y) = T3NativeFullEnergy.nativeMu G 0 y
    rw [NativeSplittingUngated.nativeMu_decomposition]
    simp only [map_zero, Pi.smul_apply, Pi.zero_apply, smul_zero, zero_smul, Finset.sum_const_zero, zero_add,
      map_sum, map_smul, hV]

private theorem lin_pull (ch : FormPullback.Change μ) (n a : Space → ℂ) :
    ∀ᵐ p ∂μ, lin (ch.beltrami n p) (ch.covector a p) (ch.covector a p) =
      lin (n (ch.map p)) (a (ch.map p)) (a (ch.map p)) := by
  filter_upwards [ch.unit] with p hp
  unfold lin FormPullback.Change.beltrami FormPullback.Change.covector
  rw [FormPullback.phase_variation _ _ _ _ hp]
  cases ch.anti <;> simp [FormPullback.twist, ← map_mul]

private theorem linear_odd (P : Inputs.Frame G A) (ch : FormPullback.Change μ)
    (hX : ∀ i, ch.covector (EnergyFrame.X P i) =ᵐ[μ] -(EnergyFrame.X P i))
    (n : Space → ℂ) (hn : ch.beltrami n = -n) :
    (fun p => LX P n (ch.map p)) =ᵐ[μ] fun p => -LX P n p := by
  have h (i : Fin 3) : ∀ᵐ p ∂μ,
      lin (n (ch.map p)) (EnergyFrame.X P i (ch.map p)) (EnergyFrame.X P i (ch.map p)) =
        -lin (n p) (EnergyFrame.X P i p) (EnergyFrame.X P i p) := by
    filter_upwards [lin_pull ch n (EnergyFrame.X P i), hX i] with p hp hi
    rw [← hp, hn, hi]
    simp only [Pi.neg_apply, lin, neg_mul, mul_neg, neg_neg, Complex.neg_re] <;> ring
  filter_upwards [ae_all_iff.mpr h] with p hp
  simp only [LX, pairAt, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, hp, Finset.sum_neg_distrib]

private theorem linear_even (P : Inputs.Frame G A) (ch : FormPullback.Change μ)
    (hX : ∀ i, ch.covector (EnergyFrame.X P i) =ᵐ[μ] -(EnergyFrame.X P i))
    (n : Space → ℂ) (hn : ch.beltrami n = n) :
    (fun p => LX P n (ch.map p)) =ᵐ[μ] LX P n := by
  have h (i : Fin 3) : ∀ᵐ p ∂μ,
      lin (n (ch.map p)) (EnergyFrame.X P i (ch.map p)) (EnergyFrame.X P i (ch.map p)) =
        lin (n p) (EnergyFrame.X P i p) (EnergyFrame.X P i p) := by
    filter_upwards [lin_pull ch n (EnergyFrame.X P i), hX i] with p hp hi
    rw [← hp, hn, hi]
    simp only [Pi.neg_apply, lin, mul_neg, neg_mul, neg_neg]
  filter_upwards [ae_all_iff.mpr h] with p hp
  simp only [LX, pairAt, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, hp]

/-- Pair opposite antipodal parities in the two linear-gradient terms. -/
theorem linear_cancellations (P : Inputs.Frame G A) (x y : Budgets.Triple) :
    (∫ p, wPlus G x y p * LX P (ν G x 0) p ∂μ) = 0 ∧
    (∫ p, wMinus G x y p * LX P (ν G 0 y) p ∂μ) = 0 := by
  obtain ⟨ch, hu, hv, hX, _⟩ := JoinEnergyCovectors.antipodal P x
  obtain ⟨hEvenWeight, hOddWeight⟩ := JoinEnergyWeightParity.weight_parity ch hu hv x y
  obtain ⟨hx, hy⟩ := pure_pull ch hu hv x y
  refine ⟨NativeMixedCancellation.integral_weighted_odd ch _ _ hEvenWeight (linear_odd P ch hX _ hx), ?_⟩
  simpa only [mul_comm] using
    NativeMixedCancellation.integral_weighted_odd ch _ _ (linear_even P ch hX _ hy) hOddWeight

end Bolza.KYBall.JoinEnergyLinearParity
