/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.EnergyIntegral

noncomputable section

namespace Bolza.KYBall.EnergyIntegrability

open MeasureTheory EnergyIntegral
open scoped ENNReal ComplexConjugate BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {vol : Measure Ω}

theorem bounded_mul {f g : Ω → ℝ} {K : ℝ} (hf : Integrable f vol)
    (hg : AEStronglyMeasurable g vol) (hK : ∀ᵐ p ∂vol, ‖g p‖ ≤ K) :
    Integrable (fun p => g p * f p) vol :=
  hf.mul_of_top_right (memLp_top_of_bound hg K hK)

theorem corrected_memLp {ν a u : Ω → ℂ} {k : ℝ}
    (hν : AEStronglyMeasurable ν vol) (hk : ∀ᵐ p ∂vol, ‖ν p‖ ≤ k)
    (ha : MemLp a 2 vol) (hu : MemLp u 2 vol) :
    MemLp (fun p => u p + act (ν p) (a p)) 2 vol := by
  have hprod : AEStronglyMeasurable (fun p => ν p * a p) vol :=
    (hν.aemeasurable.fun_mul ha.aemeasurable).aestronglyMeasurable
  have hact : MemLp (fun p => act (ν p) (a p)) 2 vol := by
    apply (ha.norm.const_mul k).mono'
    · exact (Complex.continuous_conj.comp_aestronglyMeasurable hprod).neg
    · filter_upwards [hk] with p hp
      simp only [act, norm_neg, Complex.norm_conj, norm_mul]
      exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  exact hu.add hact

theorem square_integrable {ν a b : Ω → ℂ} {k : ℝ}
    (hν : AEStronglyMeasurable ν vol) (hk0 : 0 ≤ k) (hk : ∀ᵐ p ∂vol, ‖ν p‖ ≤ k)
    (ha : MemLp a 2 vol) (hb : MemLp b 2 vol) :
    Integrable (fun p => ‖ν p‖ ^ 2 * base (a p) (b p)) vol := by
  apply bounded_mul (base_integrable ha hb) (hν.norm.aemeasurable.pow_const 2).aestronglyMeasurable
  filter_upwards [hk] with p hp
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hp 2

theorem inverse_integrable {ν a b : Ω → ℂ} {k : ℝ}
    (hν : AEStronglyMeasurable ν vol) (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hk : ∀ᵐ p ∂vol, ‖ν p‖ ≤ k) (ha : MemLp a 2 vol) (hb : MemLp b 2 vol) :
    Integrable (fun p => inv (ν p) (a p) (b p)) vol := by
  have hplus : Integrable (fun p => plus (ν p) (a p) (b p)) vol :=
    (base_integrable ha hb).add (lin_integrable hν hk ha hb)
  have hm : AEMeasurable (fun p => (1 - ‖ν p‖ ^ 2)⁻¹) vol :=
    ((aemeasurable_const (b := (1 : ℝ))).fun_sub (hν.norm.aemeasurable.pow_const 2)).inv
  have hbnd : ∀ᵐ p ∂vol, ‖(1 - ‖ν p‖ ^ 2)⁻¹‖ ≤ (1 - k ^ 2)⁻¹ := by
    have hc : 0 < 1 - k ^ 2 := by
      nlinarith only [mul_pos (sub_pos.mpr hk1) (show 0 < 1 + k by linarith)]
    filter_upwards [hk] with p hp
    have hd := BeltramiMatrix.det_pos (ν p) (hp.trans_lt hk1)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
    exact (inv_le_inv₀ hd hc).2 (sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) hp 2) 1)
  refine (bounded_mul hplus hm.aestronglyMeasurable hbnd).congr (ae_of_all _ fun p => ?_)
  exact (div_eq_inv_mul (plus (ν p) (a p) (b p)) (1 - ‖ν p‖ ^ 2)).symm

end Bolza.KYBall.EnergyIntegrability
