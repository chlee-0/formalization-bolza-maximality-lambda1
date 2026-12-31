/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.JoinEnergyCovectors
import Bolza.KYBall.JoinEnergyWeightParity
import Bolza.NativeChangeInner

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.JoinEnergyParity

open GluedCurve MeasureTheory WPNativeBolzaEvaluation EnergySymmetry EnergyIntegral
open scoped BigOperators InnerProductSpace ComplexConjugate

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "U" => GeneratorTransport.sourceSelected MeasurableFrame.canonicalCover G.rho

private theorem base_inner (a b : ℂ) : base a b = 4 * inner ℝ a b := by
  simp only [base, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem grad_even (P : Inputs.Frame G A) (ch : FormPullback.Change μ)
    (hX : ∀ i, ch.covector (EnergyFrame.X P i) =ᵐ[μ] -(EnergyFrame.X P i)) :
    (fun p => Inputs.gradSquare P (ch.map p)) =ᵐ[μ] Inputs.gradSquare P := by
  have h (i : Fin 3) : ∀ᵐ p ∂μ,
      Inputs.gradPair G (P.phi i) (P.phi i) (ch.map p) =
        Inputs.gradPair G (P.phi i) (P.phi i) p := by
    filter_upwards [hX i, NativeChangeInner.covector_inner ch (EnergyFrame.X P i)
      (EnergyFrame.X P i)] with p hp hq
    change base (EnergyFrame.X P i (ch.map p)) (EnergyFrame.X P i (ch.map p)) =
      base (EnergyFrame.X P i p) (EnergyFrame.X P i p)
    rw [base_inner, base_inner, ← hq, hp, Pi.neg_apply, inner_neg_left, inner_neg_right, neg_neg]
  filter_upwards [ae_all_iff.mpr h] with p hp
  exact Finset.sum_congr rfl (fun i _ => hp i)

private theorem cross_odd (P : Inputs.Frame G A) (x : Budgets.Triple)
    (ch : FormPullback.Change μ)
    (hX : ∀ i, ch.covector (EnergyFrame.X P i) =ᵐ[μ] -(EnergyFrame.X P i))
    (hY : ∀ i, ch.covector (EnergyFrame.Y P x i) =ᵐ[μ] EnergyFrame.Y P x i) :
    (fun p => XY P x (ch.map p)) =ᵐ[μ] fun p => -XY P x p := by
  have h (i : Fin 3) := NativeMixedCancellation.gradient_pair_odd ch _ _ (hX i) (hY i)
  filter_upwards [ae_all_iff.mpr h] with p hp
  simp only [XY, pairAt, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, base_inner, hp, mul_neg, Finset.sum_neg_distrib]

/-- These two integrands are odd under the actual antipodal change. -/
theorem weight_cancellations (P : Inputs.Frame G A) (x y : Budgets.Triple) :
    (∫ p, wPlus G x y p * XY P x p ∂μ) = 0 ∧
    (∫ p, wMinus G x y p * Inputs.gradSquare P p ∂μ) = 0 := by
  obtain ⟨ch, hu, hv, hX, hY⟩ := JoinEnergyCovectors.antipodal P x
  obtain ⟨hEvenWeight, hOddWeight⟩ := JoinEnergyWeightParity.weight_parity ch hu hv x y
  refine ⟨NativeMixedCancellation.integral_weighted_odd ch _ _ hEvenWeight (cross_odd P x ch hX hY), ?_⟩
  simpa only [mul_comm] using
    NativeMixedCancellation.integral_weighted_odd ch _ _ (grad_even P ch hX) hOddWeight

end Bolza.KYBall.JoinEnergyParity
