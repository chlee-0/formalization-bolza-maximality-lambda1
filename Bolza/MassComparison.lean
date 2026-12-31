/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.MassWeak

@[expose] public section
noncomputable section
namespace Bolza.MassComparison
open Complex MeasureTheory
open scoped ENNReal InnerProductSpace
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ)) (hd : ∀ u, MemLp (d u) 2 vol)
  (e : V →ₗ[ℝ] (X → ℝ)) (he : ∀ u, MemLp (e u) 2 vol)
  (hN : ∀ u, GradientForm.energy vol (d u) + 2 * MassWeak.mass vol e he u u = ‖u‖ ^ 2)

include hN in
/-- Only the admissible negative part and its gradient identity are inputs;
the sign conclusion follows by testing the shifted weak form. -/
theorem nonneg_of_negative_test (u n : V)
    (hen : ∀ᵐ x ∂vol, e n x = min (e u x) 0)
    (hgrad : NonlinearForm.integralForm vol d hd u n = NonlinearForm.integralForm vol d hd n n)
    (hweak : MassWeak.shifted vol d hd e he u n ≤ 0) : ∀ᵐ x ∂vol, 0 ≤ e u x := by
  have hm : MassWeak.mass vol e he u n = MassWeak.mass vol e he n n := by
    rw [MassWeak.mass_apply, MassWeak.mass_apply]
    apply integral_congr_ae
    filter_upwards [hen] with x hx
    rw [hx]
    by_cases hu : e u x ≤ 0
    · rw [min_eq_left hu]
    · rw [min_eq_right (le_of_not_ge hu)]; ring
  have hs : MassWeak.shifted vol d hd e he u n = ‖n‖ ^ 2 := by
    rw [MassWeak.shifted_apply, hgrad, hm, NonlinearForm.integralForm_diag]
    exact hN n
  rw [hs] at hweak
  have hn : n = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg n])
  filter_upwards [hen] with x hx
  have hz : e n x = 0 := by rw [hn]; simp
  exact min_eq_right_iff.mp (hx.symm.trans hz)

variable (neg : V → V)
  (heneg : ∀ u, ∀ᵐ x ∂vol, e (neg u) x = min (e u x) 0)
  (hgradneg : ∀ u, NonlinearForm.integralForm vol d hd u (neg u) =
    NonlinearForm.integralForm vol d hd (neg u) (neg u))

include heneg hgradneg in
theorem solution_nonneg (f : X → ℝ) (hf : MemLp f 2 vol) (hf0 : ∀ᵐ x ∂vol, 0 ≤ f x) :
    ∀ᵐ x ∂vol, 0 ≤ e (MassWeak.solution vol d hd e he hN f hf) x := by
  let u := MassWeak.solution vol d hd e he hN f hf
  apply nonneg_of_negative_test vol d hd e he hN u (neg u) (heneg u) (hgradneg u)
  have hw : MassWeak.shifted vol d hd e he u (neg u) = ∫ x, f x * e (neg u) x ∂vol := by
    rw [MassWeak.shifted_apply, MassWeak.mass_apply]
    exact MassWeak.solution_weak vol d hd e he hN f hf (neg u)
  rw [hw]
  apply integral_nonpos_of_ae
  filter_upwards [hf0, heneg u] with x hx hn
  rw [hn]
  exact mul_nonpos_of_nonneg_of_nonpos hx (min_le_right _ _)

include heneg hgradneg in
theorem solution_upper (f : X → ℝ) (hf : MemLp f 2 vol) (K : ℝ)
    (hfK : ∀ᵐ x ∂vol, f x ≤ K) (one : V)
    (heone : ∀ᵐ x ∂vol, e one x = 1) (hdone : d one = 0) :
    ∀ᵐ x ∂vol, e (MassWeak.solution vol d hd e he hN f hf) x ≤ K / 2 := by
  let u := MassWeak.solution vol d hd e he hN f hf
  let w : V := (K / 2) • one - u
  let n := neg w
  have hq : NonlinearForm.integralForm vol d hd one n = 0 := by
    apply abs_eq_zero.mp
    apply le_antisymm
    · simpa [hdone, GradientForm.energy] using NonlinearForm.integralForm_cauchy vol d hd one n
    · exact abs_nonneg _
  have hu : MassWeak.shifted vol d hd e he u n = ∫ x, f x * e n x ∂vol := by
    rw [MassWeak.shifted_apply, MassWeak.mass_apply]
    exact MassWeak.solution_weak vol d hd e he hN f hf n
  have hw : MassWeak.shifted vol d hd e he w n = ∫ x, (K * e one x - f x) * e n x ∂vol := by
    change MassWeak.shifted vol d hd e he ((K / 2) • one - u) n = _
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, hu]
    rw [MassWeak.shifted_apply, hq, zero_add, MassWeak.mass_apply]
    have hprod : (fun x => (K * e one x - f x) * e n x) =
        (fun x => K * (e one x * e n x) - f x * e n x) := by funext x; ring
    rw [hprod, integral_sub (f := fun x => K * (e one x * e n x))
      (g := fun x => f x * e n x)
      (((he one).integrable_mul (he n)).const_mul K) (hf.integrable_mul (he n)), integral_const_mul]
    simp only [smul_eq_mul]
    ring
  have hpos : ∀ᵐ x ∂vol, 0 ≤ e w x := by
    apply nonneg_of_negative_test vol d hd e he hN w n (heneg w) (hgradneg w)
    rw [hw]
    apply integral_nonpos_of_ae
    filter_upwards [hfK, heone, heneg w] with x hf' h1 hn
    change (K * e one x - f x) * e (neg w) x ≤ 0
    rw [h1, hn, mul_one]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hf') (min_le_right _ _)
  filter_upwards [hpos, heone] with x hx h1
  have hwx : e w x = (K / 2) * e one x - e u x := by simp [w]
  rw [hwx, h1, mul_one] at hx
  linarith

variable [IsFiniteMeasure vol]

def psi2 (mu : X → ℂ) (k : ℝ) (hk : 0 ≤ k)
    (hmu : AEStronglyMeasurable mu vol) (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k) : V :=
  MassWeak.solution vol d hd e he hN (MassWeak.forcing mu)
    (MassWeak.forcing_memLp vol mu k hk hmu hm)

include heneg hgradneg in
theorem psi2_bounds (mu : X → ℂ) (k : ℝ) (hk : 0 ≤ k)
    (hmu : AEStronglyMeasurable mu vol) (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k)
    (one : V) (heone : ∀ᵐ x ∂vol, e one x = 1) (hdone : d one = 0) :
    ∀ᵐ x ∂vol, 0 ≤ e (psi2 vol d hd e he hN mu k hk hmu hm) x ∧
      e (psi2 vol d hd e he hN mu k hk hmu hm) x ≤ k ^ 2 / 2 := by
  have hlo := solution_nonneg vol d hd e he hN neg heneg hgradneg (MassWeak.forcing mu)
    (MassWeak.forcing_memLp vol mu k hk hmu hm) (Filter.Eventually.of_forall (fun x => sq_nonneg ‖mu x‖))
  have hhi := solution_upper vol d hd e he hN neg heneg hgradneg (MassWeak.forcing mu)
    (MassWeak.forcing_memLp vol mu k hk hmu hm) (k ^ 2) (by
      filter_upwards [hm] with x hx
      change ‖mu x‖ ^ 2 ≤ k ^ 2
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (add_nonneg hk (norm_nonneg (mu x)))]) one heone hdone
  exact hlo.and hhi

def coefficient (mu : X → ℂ) (k : ℝ) (hk : 0 ≤ k)
    (hmu : AEStronglyMeasurable mu vol) (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k) (x : X) : ℝ :=
  2 * e (psi2 vol d hd e he hN mu k hk hmu hm) x - MassWeak.forcing mu x

include heneg hgradneg in
theorem coefficient_bound (mu : X → ℂ) (k : ℝ) (hk : 0 ≤ k)
    (hmu : AEStronglyMeasurable mu vol) (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k)
    (one : V) (heone : ∀ᵐ x ∂vol, e one x = 1) (hdone : d one = 0) :
    ∀ᵐ x ∂vol, |coefficient vol d hd e he hN mu k hk hmu hm x| ≤ k ^ 2 := by
  filter_upwards [psi2_bounds vol d hd e he hN neg heneg hgradneg mu k hk hmu hm one heone hdone, hm] with x hx hm'
  have hsq : ‖mu x‖ ^ 2 ≤ k ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm') (add_nonneg hk (norm_nonneg (mu x)))]
  change |2 * e (psi2 vol d hd e he hN mu k hk hmu hm) x - ‖mu x‖ ^ 2| ≤ _
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg ‖mu x‖]

end Bolza.MassComparison

namespace Bolza.MassComparison
open Complex MeasureTheory
open scoped ENNReal

theorem model_negative_values (u : ℝ) : ∀ᵐ x : ℝ ∂Measure.dirac 0,
    MassWeak.modelValues (min u 0) x = min (MassWeak.modelValues u x) 0 := by
  filter_upwards [] with x
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  by_cases hu : u ≤ 0
  · have hv : u / Real.sqrt 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu hs.le
    simp [MassWeak.modelValues, min_eq_left hu, min_eq_left hv]
  · have hv : 0 ≤ u / Real.sqrt 2 := div_nonneg (le_of_not_ge hu) hs.le
    simp [MassWeak.modelValues, min_eq_right (le_of_not_ge hu), min_eq_right hv]

theorem model_gradient_zero (u v : ℝ) :
    NonlinearForm.integralForm (Measure.dirac (0 : ℝ)) 0 MassWeak.model_gradient_memLp u v = 0 := by
  apply abs_eq_zero.mp
  apply le_antisymm
  · simpa [GradientForm.energy] using NonlinearForm.integralForm_cauchy
      (Measure.dirac (0 : ℝ)) 0 MassWeak.model_gradient_memLp u v
  · exact abs_nonneg _

theorem model_one : ∀ᵐ x : ℝ ∂Measure.dirac 0, MassWeak.modelValues (Real.sqrt 2) x = 1 := by
  filter_upwards [] with x
  simp [MassWeak.modelValues, ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]

theorem model_comparison : ∀ᵐ x : ℝ ∂Measure.dirac 0,
    0 ≤ MassWeak.modelValues MassWeak.modelSolution x ∧
      MassWeak.modelValues MassWeak.modelSolution x ≤ 1 / 32 := by
  have h := psi2_bounds (Measure.dirac (0 : ℝ)) 0 MassWeak.model_gradient_memLp
    MassWeak.modelValues MassWeak.model_values_memLp MassWeak.model_norm (fun u => min u 0)
    model_negative_values (fun u => by rw [model_gradient_zero, model_gradient_zero])
    (fun _ => (1 / 4 : ℂ)) (1 / 4) (by norm_num) aestronglyMeasurable_const
    GradientForm.quarter_bound (Real.sqrt 2) model_one rfl
  norm_num only [show (1 / 4 : ℝ) ^ 2 / 2 = 1 / 32 by norm_num] at h
  exact h

theorem model_coefficient : coefficient (Measure.dirac (0 : ℝ)) 0 MassWeak.model_gradient_memLp
    MassWeak.modelValues MassWeak.model_values_memLp MassWeak.model_norm
    (fun _ => (1 / 4 : ℂ)) (1 / 4) (by norm_num) aestronglyMeasurable_const
    GradientForm.quarter_bound 0 = 0 := by
  change 2 * MassWeak.modelValues MassWeak.modelSolution 0 - MassWeak.forcing (fun _ => (1 / 4 : ℂ)) 0 = 0
  rw [MassWeak.model_solution_value]
  norm_num [MassWeak.forcing]

end Bolza.MassComparison
