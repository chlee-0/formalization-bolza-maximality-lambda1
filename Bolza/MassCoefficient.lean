/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.MassComparison

@[expose] public section
noncomputable section
namespace Bolza.MassCoefficient
open Complex MeasureTheory
open scoped ENNReal
variable {X V : Type*} [MeasurableSpace X] [AddCommGroup V] [Module ℝ V]

def complexValues (e : V →ₗ[ℝ] (X → ℝ)) : V →ₗ[ℝ] (X → ℂ) where
  toFun u x := (e u x : ℂ)
  map_add' u v := by ext x; simp
  map_smul' r u := by ext x; simp [Complex.real_smul]

theorem complex_memLp (vol : Measure X) (e : V →ₗ[ℝ] (X → ℝ))
    (he : ∀ u, MemLp (e u) 2 vol) (u : V) : MemLp (complexValues e u) 2 vol := (he u).ofReal

theorem values_energy (vol : Measure X) (e : V →ₗ[ℝ] (X → ℝ))
    (he : ∀ u, MemLp (e u) 2 vol) (u : V) :
    GradientForm.energy vol (complexValues e u) = 4 * MassWeak.mass vol e he u u := by
  rw [MassWeak.mass_diag, GradientForm.energy]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  simp [complexValues, Real.norm_eq_abs, sq_abs]

variable (vol : Measure X) (e : V →ₗ[ℝ] (X → ℝ)) (he : ∀ u, MemLp (e u) 2 vol)
  (c : X → ℝ) (K : ℝ) (hc : AEStronglyMeasurable c vol) (hb : ∀ᵐ x ∂vol, |c x| ≤ K)

include hc in
theorem complex_measurable : AEStronglyMeasurable (fun x => (c x : ℂ)) vol :=
  (Complex.continuous_ofReal.measurable.comp_aemeasurable hc.aemeasurable).aestronglyMeasurable

include hb in
theorem complex_bound : ∀ᵐ x ∂vol, ‖(c x : ℂ)‖ ≤ K := by
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hb

/-- Reuse the already constructed bounded-coefficient L² product form.
The -1/8 factor cancels Q1's -8; this is the mass pairing, not gradient energy. -/
def form : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  (-1 / 8 : ℝ) • GradientForm.l2Form vol (complexValues e) (complex_memLp vol e he)
    (fun x => (c x : ℂ)) K (complex_measurable vol c hc) (complex_bound vol c K hb)

include he hc hb in
theorem integrable_product (u v : V) : Integrable (fun x => c x * e u x * e v x) vol := by
  have hcL : MemLp c ∞ vol := memLp_top_of_bound hc K (by simpa only [Real.norm_eq_abs] using hb)
  have hi := ((he u).integrable_mul (he v)).mul_of_top_right hcL
  apply hi.congr
  filter_upwards [] with x
  simp only [Pi.mul_apply]
  ring

theorem form_apply (u v : V) : form vol e he c K hc hb u v = ∫ x, c x * e u x * e v x ∂vol := by
  change (-1 / 8 : ℝ) * (-8 * ∫ x,
    ((c x : ℂ) * complexValues e u x * complexValues e v x).re ∂vol) = _
  have hi : (∫ x, ((c x : ℂ) * complexValues e u x * complexValues e v x).re ∂vol) =
      ∫ x, c x * e u x * e v x ∂vol := by
    apply integral_congr_ae
    filter_upwards [] with x
    simp [complexValues, Complex.mul_re, Complex.mul_im]
  rw [hi]
  ring

theorem form_symm (u v : V) : form vol e he c K hc hb u v = form vol e he c K hc hb v u := by
  rw [form_apply, form_apply]
  apply integral_congr_ae
  filter_upwards [] with x
  ring

theorem form_domination (hK : 0 ≤ K) (u v : V) : |form vol e he c K hc hb u v| ≤
    K * Real.sqrt (MassWeak.mass vol e he u u) * Real.sqrt (MassWeak.mass vol e he v v) := by
  have h := GradientForm.variation_le_energy hK (complex_measurable vol c hc)
    (complex_bound vol c K hb) (complex_memLp vol e he u) (complex_memLp vol e he v)
  rw [values_energy vol e he u, values_energy vol e he v,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at h
  change |(-1 / 8 : ℝ) * FormPullback.variation vol (fun x => (c x : ℂ))
    (complexValues e u) (complexValues e v)| ≤ _
  rw [abs_mul, show |(-1 / 8 : ℝ)| = 1 / 8 by norm_num]
  have hs : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hs] at h
  nlinarith

theorem form_transfer (hK : 0 ≤ K) (u v u' v' : V) (Eu Ev : ℝ)
    (hEu : MassWeak.mass vol e he (u' - u) (u' - u) ≤ Eu)
    (hEv : MassWeak.mass vol e he (v' - v) (v' - v) ≤ Ev) :
    |form vol e he c K hc hb u' v' - form vol e he c K hc hb u v| ≤
      K * (Real.sqrt Eu * Real.sqrt (MassWeak.mass vol e he v v) +
        Real.sqrt (MassWeak.mass vol e he u u) * Real.sqrt Ev + Real.sqrt Eu * Real.sqrt Ev) :=
  BilinearTransfer.transfer_of_energy_le (MassWeak.mass vol e he) (form vol e he c K hc hb)
    K hK (form_domination vol e he c K hc hb hK) u v u' v' Eu Ev hEu hEv

end Bolza.MassCoefficient

namespace Bolza.MassComparison
open Complex MeasureTheory
open scoped ENNReal
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable (vol : Measure X) [IsFiniteMeasure vol]
  (d : V →ₗ[ℝ] (X → ℂ)) (hd : ∀ u, MemLp (d u) 2 vol)
  (e : V →ₗ[ℝ] (X → ℝ)) (he : ∀ u, MemLp (e u) 2 vol)
  (hN : ∀ u, GradientForm.energy vol (d u) + 2 * MassWeak.mass vol e he u u = ‖u‖ ^ 2)
  (neg : V → V) (heneg : ∀ u, ∀ᵐ x ∂vol, e (neg u) x = min (e u x) 0)
  (hgradneg : ∀ u, NonlinearForm.integralForm vol d hd u (neg u) =
    NonlinearForm.integralForm vol d hd (neg u) (neg u))
  (one : V) (heone : ∀ᵐ x ∂vol, e one x = 1) (hdone : d one = 0)
  (mu : X → ℂ) (k : ℝ) (hk : 0 ≤ k) (hmu : AEStronglyMeasurable mu vol)
  (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k)

theorem coefficient_measurable : AEStronglyMeasurable (coefficient vol d hd e he hN mu k hk hmu hm) vol := by
  exact ((he (psi2 vol d hd e he hN mu k hk hmu hm)).aestronglyMeasurable.const_mul 2).sub
    (hmu.norm.aemeasurable.pow_const (2 : ℕ)).aestronglyMeasurable

include heone in
theorem coefficient_integrable : Integrable (coefficient vol d hd e he hN mu k hk hmu hm) vol := by
  let p := psi2 vol d hd e he hN mu k hk hmu hm
  have hpsi : Integrable (e p) vol := by
    apply ((he p).integrable_mul (he one)).congr
    filter_upwards [heone] with x hx
    simp [hx]
  have hf : Integrable (MassWeak.forcing mu) vol := by
    apply ((MassWeak.forcing_memLp vol mu k hk hmu hm).integrable_mul (he one)).congr
    filter_upwards [heone] with x hx
    simp [hx]
  change Integrable (fun x => 2 * e p x - MassWeak.forcing mu x) vol
  apply ((hpsi.const_mul 2).sub hf).congr
  filter_upwards [] with x
  simp only [Pi.sub_apply]

include heone hdone in
/-- Testing the actual weak equation with the constant element fixes the mean
of the constructed second mass coefficient. No nonlinear area expansion is used. -/
theorem coefficient_integral_zero : ∫ x, coefficient vol d hd e he hN mu k hk hmu hm x ∂vol = 0 := by
  let p := psi2 vol d hd e he hN mu k hk hmu hm
  have hpsi : Integrable (e p) vol := by
    apply ((he p).integrable_mul (he one)).congr
    filter_upwards [heone] with x hx
    simp [hx]
  have hf : Integrable (MassWeak.forcing mu) vol := by
    apply ((MassWeak.forcing_memLp vol mu k hk hmu hm).integrable_mul (he one)).congr
    filter_upwards [heone] with x hx
    simp [hx]
  have hq : NonlinearForm.integralForm vol d hd p one = 0 := by
    apply abs_eq_zero.mp
    apply le_antisymm
    · simpa [hdone, GradientForm.energy] using NonlinearForm.integralForm_cauchy vol d hd p one
    · exact abs_nonneg _
  have h := MassWeak.solution_weak vol d hd e he hN (MassWeak.forcing mu)
    (MassWeak.forcing_memLp vol mu k hk hmu hm) one
  change NonlinearForm.integralForm vol d hd p one +
    2 * ∫ x, e p x * e one x ∂vol = ∫ x, MassWeak.forcing mu x * e one x ∂vol at h
  have heq (f : X → ℝ) : (∫ x, f x * e one x ∂vol) = ∫ x, f x ∂vol := by
    apply integral_congr_ae
    filter_upwards [heone] with x hx
    simp [hx]
  rw [hq, heq, heq] at h
  change ∫ x, 2 * e p x - MassWeak.forcing mu x ∂vol = 0
  rw [integral_sub (f := fun x => 2 * e p x) (g := MassWeak.forcing mu) (hpsi.const_mul 2) hf,
    integral_const_mul]
  linarith

def mass2 : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  MassCoefficient.form vol e he (coefficient vol d hd e he hN mu k hk hmu hm) (k ^ 2)
    (coefficient_measurable vol d hd e he hN mu k hk hmu hm)
    (coefficient_bound vol d hd e he hN neg heneg hgradneg mu k hk hmu hm one heone hdone)

theorem mass2_apply (u v : V) :
    mass2 vol d hd e he hN neg heneg hgradneg one heone hdone mu k hk hmu hm u v =
      ∫ x, (2 * e (psi2 vol d hd e he hN mu k hk hmu hm) x - ‖mu x‖ ^ 2) * e u x * e v x ∂vol :=
  MassCoefficient.form_apply _ _ _ _ _ _ _ u v

theorem mass2_domination (u v : V) :
    |mass2 vol d hd e he hN neg heneg hgradneg one heone hdone mu k hk hmu hm u v| ≤
      k ^ 2 * Real.sqrt (MassWeak.mass vol e he u u) * Real.sqrt (MassWeak.mass vol e he v v) :=
  MassCoefficient.form_domination _ _ _ _ _ _ _ (sq_nonneg k) u v

theorem mass2_transfer (u v u' v' : V) (Eu Ev : ℝ)
    (hEu : MassWeak.mass vol e he (u' - u) (u' - u) ≤ Eu)
    (hEv : MassWeak.mass vol e he (v' - v) (v' - v) ≤ Ev) :
    |mass2 vol d hd e he hN neg heneg hgradneg one heone hdone mu k hk hmu hm u' v' -
      mass2 vol d hd e he hN neg heneg hgradneg one heone hdone mu k hk hmu hm u v| ≤
      k ^ 2 * (Real.sqrt Eu * Real.sqrt (MassWeak.mass vol e he v v) +
        Real.sqrt (MassWeak.mass vol e he u u) * Real.sqrt Ev + Real.sqrt Eu * Real.sqrt Ev) :=
  BilinearTransfer.transfer_of_energy_le (MassWeak.mass vol e he) _ _ (sq_nonneg k)
    (mass2_domination vol d hd e he hN neg heneg hgradneg one heone hdone mu k hk hmu hm)
    u v u' v' Eu Ev hEu hEv

end Bolza.MassComparison

namespace Bolza.MassCoefficient
open MeasureTheory
open scoped ENNReal

theorem model_memLp (u : ℝ) : MemLp (GradientForm.realDirection u) 2 (Measure.dirac (0 : ℝ)) := memLp_const u

theorem positive_model : form (Measure.dirac (0 : ℝ)) GradientForm.realDirection model_memLp
    (fun _ => (1 / 4 : ℝ)) (1 / 4) aestronglyMeasurable_const
    (Filter.Eventually.of_forall (fun _ => by norm_num)) 1 1 = 1 / 4 := by
  rw [form_apply]
  norm_num [GradientForm.realDirection]

theorem negative_model : form (Measure.dirac (0 : ℝ)) GradientForm.realDirection model_memLp
    (fun _ => (-1 / 4 : ℝ)) (1 / 4) aestronglyMeasurable_const
    (Filter.Eventually.of_forall (fun _ => by norm_num)) 1 1 = -1 / 4 := by
  rw [form_apply]
  norm_num [GradientForm.realDirection]

end Bolza.MassCoefficient
