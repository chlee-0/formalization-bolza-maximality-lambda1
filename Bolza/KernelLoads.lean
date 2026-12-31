/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.KernelForm

@[expose] public section
noncomputable section
namespace Bolza.KernelLoads
open Complex MeasureTheory
open scoped ENNReal BigOperators
variable {X I : Type*} [MeasurableSpace X]

theorem holder_four_four_two : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
    have hi : (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ * 2⁻¹ := by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    rw [hi, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]⟩

/-- The corrected trial-square load needs L⁴, rather than L² alone. -/
theorem squares_memLp (vol : Measure X) (values : I → X → ℝ)
    (hv : ∀ i, MemLp (values i) 4 vol) (s : Finset I) :
    MemLp (fun x => ∑ i ∈ s, (values i x) ^ 2) 2 vol := by
  classical
  letI := holder_four_four_two
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (MemLp.zero' : MemLp (fun _ : X => (0 : ℝ)) 2 vol)
  | @insert i s hi ih =>
    have hsq : MemLp (fun x => (values i x) ^ 2) 2 vol := by
      have hprod : MemLp (values i * values i) 2 vol := (hv i).mul (hv i)
      apply MemLp.ae_eq _ hprod
      filter_upwards [] with x
      simp only [Pi.mul_apply, pow_two]
    apply MemLp.ae_eq _ (hsq.add ih)
    filter_upwards [] with x
    simp only [Pi.add_apply, Finset.sum_insert hi]

theorem weighted_memLp (vol : Measure X) (mu : X → ℂ) (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
    (hmu : AEStronglyMeasurable mu vol) (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k)
    (W : X → ℝ) (hW : MemLp W 2 vol) : MemLp (fun x => KernelForm.weight mu x * W x) 2 vol := by
  apply hW.norm.mono'
  · exact ((aemeasurable_const.fun_sub (hmu.aemeasurable.norm.pow_const (2 : ℕ))).fun_mul
      hW.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  · have hw := KernelForm.weight_bound vol mu k hk hk1 hm 1 (by norm_num)
    filter_upwards [hw] with x hx
    have hx' : |KernelForm.weight mu x| ≤ 1 := by simpa only [one_mul] using hx
    simpa only [Real.norm_eq_abs, abs_mul, one_mul] using
      mul_le_mul_of_nonneg_right hx' (abs_nonneg (W x))

theorem weighted_squares_memLp (vol : Measure X) (mu : X → ℂ) (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
    (hmu : AEStronglyMeasurable mu vol) (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k)
    (values : I → X → ℝ) (hv : ∀ i, MemLp (values i) 4 vol) (s : Finset I) :
    MemLp (fun x => KernelForm.weight mu x * ∑ i ∈ s, (values i x) ^ 2) 2 vol :=
  weighted_memLp vol mu k hk hk1 hmu hm _ (squares_memLp vol values hv s)

theorem weighted_squares_nonneg (vol : Measure X) (mu : X → ℂ) (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
    (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k) (values : I → X → ℝ) (s : Finset I) :
    ∀ᵐ x ∂vol, 0 ≤ KernelForm.weight mu x * ∑ i ∈ s, (values i x) ^ 2 := by
  filter_upwards [hm] with x hx
  apply mul_nonneg _ (Finset.sum_nonneg (fun i _ => sq_nonneg _))
  unfold KernelForm.weight
  have hs : ‖mu x‖ ^ 2 ≤ k ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (add_nonneg hk (norm_nonneg (mu x)))]
  nlinarith [mul_pos (sub_pos.mpr hk1) (by linarith : 0 < 1 + k)]

theorem triple_memLp : MemLp (fun x : ℝ => KernelForm.weight (fun _ => (1 / 4 : ℂ)) x *
    ∑ i : Fin 3, ((fun (_ : Fin 3) (_ : ℝ) => (1 : ℝ)) i x) ^ 2) 2 (Measure.dirac 0) :=
  weighted_squares_memLp (Measure.dirac (0 : ℝ)) (fun _ => (1 / 4 : ℂ)) (1 / 4)
    (by norm_num) (by norm_num) aestronglyMeasurable_const GradientForm.quarter_bound
    (fun (_ : Fin 3) (_ : ℝ) => (1 : ℝ)) (fun _ => memLp_const 1) Finset.univ

theorem triple_model : (fun x : ℝ => KernelForm.weight (fun _ => (1 / 4 : ℂ)) x *
    ∑ i : Fin 3, ((fun (_ : Fin 3) (_ : ℝ) => (1 : ℝ)) i x) ^ 2) 0 = 45 / 16 := by
  norm_num [KernelForm.weight]

end Bolza.KernelLoads
