/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.DensityMass

@[expose] public section
noncomputable section
namespace Bolza.ConeMass
open Complex MeasureTheory
open scoped ENNReal
variable {X V : Type*} [MeasurableSpace X] [AddCommGroup V] [Module ℝ V]
  (vol : Measure X) [IsFiniteMeasure vol]
  (e : V →ₗ[ℝ] (X → ℝ)) (he : ∀ u, MemLp (e u) 2 vol)
  (mu : X → ℂ) (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
  (hmu : AEStronglyMeasurable mu vol) (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k)

def massDensity (mu : X → ℂ) : X → ℝ := MassWeak.forcing mu

include hmu in
theorem mass_measurable : AEStronglyMeasurable (massDensity mu) vol :=
  (hmu.aemeasurable.norm.pow_const (2 : ℕ)).aestronglyMeasurable

include hk hm in
theorem mass_bound : ∀ᵐ x ∂vol, |massDensity mu x| ≤ k ^ 2 := by
  filter_upwards [hm] with x hx
  change |‖mu x‖ ^ 2| ≤ k ^ 2
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (add_nonneg hk (norm_nonneg (mu x)))]

include hk hk1 hm in
theorem weight_bounds : ∀ᵐ x ∂vol, 1 - k ^ 2 ≤ KernelForm.weight mu x ∧ KernelForm.weight mu x ≤ 1 := by
  filter_upwards [mass_bound vol mu k hk hm] with x hx
  change |‖mu x‖ ^ 2| ≤ k ^ 2 at hx
  rw [abs_of_nonneg (sq_nonneg _)] at hx
  unfold KernelForm.weight
  constructor <;> nlinarith [sq_nonneg ‖mu x‖]

include hk hk1 in
theorem weight_lower_pos : 0 < 1 - k ^ 2 := by
  nlinarith [mul_pos (sub_pos.mpr hk1) (by linarith : 0 < 1 + k)]

def form : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := DensityMass.form vol e he (KernelForm.weight mu) 1
  ((weight_bounds vol mu k hk hk1 hm).mono (fun _ hx => hx.2))

local notation "M" => form vol e he mu k hk hk1 hm
local notation "M0" => MassWeak.mass vol e he

include hmu in
theorem weight_measurable : AEStronglyMeasurable (KernelForm.weight mu) vol := by
  exact (aemeasurable_const.fun_sub (hmu.aemeasurable.norm.pow_const (2 : ℕ))).aestronglyMeasurable

include hk hk1 hm in
theorem weight_nonneg : ∀ᵐ x ∂vol, 0 ≤ KernelForm.weight mu x :=
  (weight_bounds vol mu k hk hk1 hm).mono (fun _ hx => (weight_lower_pos k hk hk1).le.trans hx.1)

include hmu in
theorem form_apply (u v : V) : M u v = ∫ x, KernelForm.weight mu x * e u x * e v x ∂vol :=
  DensityMass.form_apply vol e he _ 1 _ (weight_measurable vol mu hmu) (weight_nonneg vol mu k hk hk1 hm) u v

include he hk hmu hm in
theorem integral_mass_product (u v : V) : Integrable (fun x => massDensity mu x * e u x * e v x) vol :=
  MassCoefficient.integrable_product vol e he _ (k ^ 2) (mass_measurable vol mu hmu)
    (mass_bound vol mu k hk hm) u v

include hmu in
theorem form_difference (u v : V) : M u v = M0 u v - ∫ x, massDensity mu x * e u x * e v x ∂vol := by
  rw [form_apply vol e he mu k hk hk1 hmu hm, MassWeak.mass_apply]
  have hi : Integrable (fun x => e u x * e v x) vol := by
    apply ((he u).integrable_mul (he v)).congr
    filter_upwards [] with x
    simp only [Pi.mul_apply]
  rw [← integral_sub (f := fun x => e u x * e v x)
    (g := fun x => massDensity mu x * e u x * e v x) hi (integral_mass_product vol e he mu k hk hmu hm u v)]
  apply integral_congr_ae
  filter_upwards [] with x
  unfold KernelForm.weight massDensity MassWeak.forcing
  ring

include hmu in
theorem total (one : V) (hone : ∀ᵐ x ∂vol, e one x = 1) :
    M one one = vol.real Set.univ - ∫ x, massDensity mu x ∂vol := by
  rw [form_difference vol e he mu k hk hk1 hmu hm, SchurMass.total_mass vol e he one hone]
  congr 1
  apply integral_congr_ae
  filter_upwards [hone] with x hx
  rw [hx, mul_one, mul_one]

theorem total_pos (hvol : 0 < vol.real Set.univ) (one : V) (hone : ∀ᵐ x ∂vol, e one x = 1) :
    0 < M one one :=
  DensityMass.constant_pos vol e he hvol _ (1 - k ^ 2) 1 (weight_lower_pos k hk hk1)
    ((weight_bounds vol mu k hk hk1 hm).mono (fun _ hx => hx.1)) _ one hone

include hmu in
/-- The exact cone denominator. WP normalization has not been used to replace
integral |mu|² by a coordinate norm. -/
theorem denominator (hvol : 0 < vol.real Set.univ) (one : V)
    (hone : ∀ᵐ x ∂vol, e one x = 1) (u : V) (hnorm : M0 u u = 1)
    (hmean : M0 one u = 0) :
    SchurMass.form M one u u = 1 - (∫ x, massDensity mu x * (e u x) ^ 2 ∂vol) -
      (∫ x, massDensity mu x * e u x ∂vol) ^ 2 / (vol.real Set.univ - ∫ x, massDensity mu x ∂vol) := by
  have hs : ∀ u v, M u v = M v u := MassWeak.mass_symm _ _ _
  rw [SchurMass.form_apply M one hs (ne_of_gt (total_pos vol e he mu k hk hk1 hm hvol one hone))]
  have hdiag : M u u = 1 - ∫ x, massDensity mu x * (e u x) ^ 2 ∂vol := by
    rw [form_difference vol e he mu k hk hk1 hmu hm, hnorm]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  have hfirst : M one u = -(∫ x, massDensity mu x * e u x ∂vol) := by
    rw [form_difference vol e he mu k hk hk1 hmu hm, hmean, zero_sub]
    congr 1
    apply integral_congr_ae
    filter_upwards [hone] with x hx
    rw [hx, mul_one]
  rw [hdiag, hfirst, total vol e he mu k hk hk1 hmu hm one hone]
  ring

/-- The source cone deficit, with the actual nonlinear energy expansion and
mean correction. This needs no energy-only Dirichlet norm assumption. -/
theorem deficit_expansion (d : V →ₗ[ℝ] (X → ℂ)) (hd : ∀ u, MemLp (d u) 2 vol)
    (hvol : 0 < vol.real Set.univ) (one : V) (hone : ∀ᵐ x ∂vol, e one x = 1)
    (u : V) (hnorm : M0 u u = 1) (hmean : M0 one u = 0) (Lambda : ℝ)
    (henergy : GradientForm.energy vol (d u) = Lambda) :
    NonlinearEnergy.energy vol mu (d u) - Lambda * SchurMass.form M one u u =
      FormPullback.variation vol mu (d u) (d u) +
        HigherEnergy.quadratic vol d hd mu k hk hmu hm u u +
        HigherEnergy.cubic vol d hd mu k hk hmu hm u u +
        HigherEnergy.quartic vol d hd mu k hk hk1 hmu hm u u +
        Lambda * (∫ x, massDensity mu x * (e u x) ^ 2 ∂vol) +
        Lambda * (∫ x, massDensity mu x * e u x ∂vol) ^ 2 /
          (vol.real Set.univ - ∫ x, massDensity mu x ∂vol) := by
  rw [HigherEnergy.energy_decomposition vol d hd mu k hk hk1 hmu hm,
    henergy, denominator vol e he mu k hk hk1 hmu hm hvol one hone u hnorm hmean]
  ring

end Bolza.ConeMass
