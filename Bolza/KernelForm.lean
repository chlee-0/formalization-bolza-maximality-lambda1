/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.MassCoefficient

@[expose] public section
noncomputable section
namespace Bolza.KernelForm
open Complex MeasureTheory
open scoped ENNReal InnerProductSpace

def weight {X : Type*} (mu : X → ℂ) (x : X) : ℝ := 1 - ‖mu x‖ ^ 2

def coercivity (k cs : ℝ) : ℝ := min ((1 - k) / (1 + k)) (cs * (1 - k ^ 2) / 2)

theorem coercivity_pos (k cs : ℝ) (hk : 0 ≤ k) (hk1 : k < 1) (hcs : 0 < cs) : 0 < coercivity k cs := by
  unfold coercivity
  apply lt_min
  · exact div_pos (by linarith) (by linarith)
  · apply div_pos _ (by norm_num)
    apply mul_pos hcs
    nlinarith [mul_pos (sub_pos.mpr hk1) (by linarith : 0 < 1 + k)]

variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ)) (hd : ∀ u, MemLp (d u) 2 vol)
  (e : V →ₗ[ℝ] (X → ℝ)) (he : ∀ u, MemLp (e u) 2 vol)
  (hN : ∀ u, GradientForm.energy vol (d u) + 2 * MassWeak.mass vol e he u u = ‖u‖ ^ 2)

include hN in
theorem energy_le_norm_sq (u : V) : GradientForm.energy vol (d u) ≤ ‖u‖ ^ 2 := by
  nlinarith [hN u, MassWeak.mass_nonneg vol e he u]

include hN in
theorem mass_sqrt_le (u : V) : Real.sqrt (MassWeak.mass vol e he u u) ≤ ‖u‖ := by
  have hm : MassWeak.mass vol e he u u ≤ ‖u‖ ^ 2 := by
    nlinarith [hN u, MassWeak.mass_nonneg vol e he u, GradientForm.energy_nonneg vol (d u)]
  simpa only [Real.sqrt_sq_eq_abs, abs_norm] using Real.sqrt_le_sqrt hm

include hN in
theorem energy_sqrt_le (u : V) : Real.sqrt (GradientForm.energy vol (d u)) ≤ ‖u‖ := by
  simpa only [Real.sqrt_sq_eq_abs, abs_norm] using Real.sqrt_le_sqrt (energy_le_norm_sq vol d e he hN u)

def boundedMass (c : X → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hc : AEStronglyMeasurable c vol) (hb : ∀ᵐ x ∂vol, |c x| ≤ K) : V →L[ℝ] V →L[ℝ] ℝ :=
  (MassCoefficient.form vol e he c K hc hb).mkContinuous₂ K (fun u v => by
    have h := MassCoefficient.form_domination vol e he c K hc hb hK u v
    apply h.trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left (mass_sqrt_le vol d e he hN u) hK)
      (mass_sqrt_le vol d e he hN v) (Real.sqrt_nonneg _) (mul_nonneg hK (norm_nonneg _)))

theorem boundedMass_apply (c : X → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hc : AEStronglyMeasurable c vol) (hb : ∀ᵐ x ∂vol, |c x| ≤ K) (u v : V) :
    boundedMass vol d e he hN c K hK hc hb u v = ∫ x, c x * e u x * e v x ∂vol :=
  MassCoefficient.form_apply _ _ _ _ _ _ _ u v

theorem boundedMass_norm_le (c : X → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hc : AEStronglyMeasurable c vol) (hb : ∀ᵐ x ∂vol, |c x| ≤ K) :
    ‖boundedMass vol d e he hN c K hK hc hb‖ ≤ K := LinearMap.mkContinuous₂_norm_le _ hK _

variable (mu : X → ℂ) (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
  (hmu : AEStronglyMeasurable mu vol) (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k)
  (cs : ℝ) (hcs : 0 < cs)

include hmu in
theorem weight_measurable : AEStronglyMeasurable (fun x => cs * weight mu x) vol := by
  change AEStronglyMeasurable (fun x => cs * (1 - ‖mu x‖ ^ 2)) vol
  exact (aemeasurable_const.fun_mul (aemeasurable_const.fun_sub (hmu.aemeasurable.norm.pow_const (2 : ℕ)))).aestronglyMeasurable

include hk hk1 hm hcs in
theorem weight_bound : ∀ᵐ x ∂vol, |cs * weight mu x| ≤ cs := by
  filter_upwards [hm] with x hx
  have hs : ‖mu x‖ ^ 2 ≤ k ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (add_nonneg hk (norm_nonneg (mu x)))]
  have hk2 : k ^ 2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hk1) (by linarith : 0 < 1 + k)]
  rw [abs_of_nonneg (mul_nonneg hcs.le (by unfold weight; linarith))]
  unfold weight
  nlinarith [mul_nonneg hcs.le (sq_nonneg ‖mu x‖)]

def massDelta (mu : X → ℂ) (cs : ℝ) (x : X) : ℝ := cs * weight mu x - 2

def massBudget (k cs : ℝ) : ℝ := |cs - 2| + cs * k ^ 2

include hmu in
theorem delta_measurable : AEStronglyMeasurable (massDelta mu cs) vol := by
  change AEStronglyMeasurable (fun x => cs * (1 - ‖mu x‖ ^ 2) - 2) vol
  exact ((aemeasurable_const.fun_mul (aemeasurable_const.fun_sub
    (hmu.aemeasurable.norm.pow_const (2 : ℕ)))).fun_sub aemeasurable_const).aestronglyMeasurable

include hk hm hcs in
theorem delta_bound : ∀ᵐ x ∂vol, |massDelta mu cs x| ≤ massBudget k cs := by
  filter_upwards [hm] with x hx
  have hs : ‖mu x‖ ^ 2 ≤ k ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (add_nonneg hk (norm_nonneg (mu x)))]
  change |cs * (1 - ‖mu x‖ ^ 2) - 2| ≤ |cs - 2| + cs * k ^ 2
  calc
    _ = |(cs - 2) - cs * ‖mu x‖ ^ 2| := by congr 1; ring
    _ ≤ |cs - 2| + |cs * ‖mu x‖ ^ 2| := abs_sub _ _
    _ ≤ _ := by rw [abs_mul, abs_of_pos hcs, abs_of_nonneg (sq_nonneg ‖mu x‖)]; nlinarith

include hcs in
theorem massBudget_nonneg : 0 ≤ massBudget k cs := add_nonneg (abs_nonneg _) (mul_nonneg hcs.le (sq_nonneg _))

def remainderForm : V →L[ℝ] V →L[ℝ] ℝ :=
  (NonlinearRemainder.form vol d hd mu k hk hk1 hmu hm).mkContinuous₂ (NonlinearRemainder.constant k)
    (fun u v => by
      have h := NonlinearRemainder.form_domination vol d hd mu k hk hk1 hmu hm u v
      apply h.trans
      exact mul_le_mul (mul_le_mul_of_nonneg_left (energy_sqrt_le vol d e he hN u)
        (NonlinearRemainder.constant_nonneg k hk1)) (energy_sqrt_le vol d e he hN v)
        (Real.sqrt_nonneg _) (mul_nonneg (NonlinearRemainder.constant_nonneg k hk1) (norm_nonneg _)))

def perturbation : V →L[ℝ] V →L[ℝ] ℝ :=
  GradientForm.boundedForm vol d hd mu k hk hmu hm (energy_le_norm_sq vol d e he hN) +
    remainderForm vol d hd e he hN mu k hk hk1 hmu hm +
    boundedMass vol d e he hN (massDelta mu cs) (massBudget k cs) (massBudget_nonneg k cs hcs)
      (delta_measurable vol mu hmu cs) (delta_bound vol mu k hk hm cs hcs)

local notation "B" => perturbation vol d hd e he hN mu k hk hk1 hmu hm cs hcs
local notation "R" => remainderForm vol d hd e he hN mu k hk hk1 hmu hm

/-- The norm uses the complete shifted form space throughout. -/
theorem perturbation_norm_le : ‖B‖ ≤ 2 * k / (1 - k) + massBudget k cs := by
  have hr : ‖R‖ ≤ NonlinearRemainder.constant k := LinearMap.mkContinuous₂_norm_le _
    (NonlinearRemainder.constant_nonneg k hk1) _
  have hm' := boundedMass_norm_le vol d e he hN (massDelta mu cs) (massBudget k cs)
    (massBudget_nonneg k cs hcs) (delta_measurable vol mu hmu cs) (delta_bound vol mu k hk hm cs hcs)
  have hq := GradientForm.norm_boundedForm_le vol d hd mu k hk hmu hm (energy_le_norm_sq vol d e he hN)
  have hsum := ContinuousLinearMap.opNorm_add_le
    (GradientForm.boundedForm vol d hd mu k hk hmu hm (energy_le_norm_sq vol d e he hN)) R
  have hall := ContinuousLinearMap.opNorm_add_le
    (GradientForm.boundedForm vol d hd mu k hk hmu hm (energy_le_norm_sq vol d e he hN) + R)
    (boundedMass vol d e he hN (massDelta mu cs) (massBudget k cs) (massBudget_nonneg k cs hcs)
      (delta_measurable vol mu hmu cs) (delta_bound vol mu k hk hm cs hcs))
  have hc : 2 * k + NonlinearRemainder.constant k = 2 * k / (1 - k) := by
    unfold NonlinearRemainder.constant
    field_simp [ne_of_gt (sub_pos.mpr hk1)]
    <;> ring
  change ‖_ + _‖ ≤ _
  linarith

theorem perturbation_symm (u v : V) : B u v = B v u := by
  change FormPullback.variation vol mu (d u) (d v) + NonlinearRemainder.form vol d hd mu k hk hk1 hmu hm u v +
    boundedMass vol d e he hN _ _ _ _ _ u v =
      FormPullback.variation vol mu (d v) (d u) + NonlinearRemainder.form vol d hd mu k hk hk1 hmu hm v u +
        boundedMass vol d e he hN _ _ _ _ _ v u
  rw [FormPullback.variation_symm vol mu (d u) (d v), NonlinearRemainder.form_symm vol d hd mu k hk hk1 hmu hm u v]
  congr 1
  exact MassCoefficient.form_symm _ _ _ _ _ _ _ u v

theorem source_pairing (u v : V) : ⟪u, v⟫_ℝ + B u v =
    NonlinearForm.integralForm vol (NonlinearForm.deformedGradient d mu)
      (NonlinearForm.deformed_memLp d hd mu k hk hk1 hmu hm) u v +
        ∫ x, (cs * weight mu x) * e u x * e v x ∂vol := by
  have ha := MassWeak.shifted_pairing vol d hd e he hN u v
  rw [MassWeak.shifted_apply] at ha
  have hmshift : (∫ x, massDelta mu cs x * e u x * e v x ∂vol) =
      (∫ x, (cs * weight mu x) * e u x * e v x ∂vol) - 2 * MassWeak.mass vol e he u v := by
    have hfun : (fun x => massDelta mu cs x * e u x * e v x) =
        (fun x => (cs * weight mu x) * e u x * e v x - 2 * (e u x * e v x)) := by
      funext x; unfold massDelta; ring
    rw [hfun, integral_sub (f := fun x => (cs * weight mu x) * e u x * e v x)
      (g := fun x => 2 * (e u x * e v x))
      (MassCoefficient.integrable_product vol e he _ cs (weight_measurable vol mu hmu cs)
        (weight_bound vol mu k hk hk1 hm cs hcs) u v) (((he u).integrable_mul (he v)).const_mul 2),
      integral_const_mul, MassWeak.mass_apply]
  change ⟪u, v⟫_ℝ + (FormPullback.variation vol mu (d u) (d v) +
    (NonlinearForm.integralForm vol (NonlinearForm.deformedGradient d mu) _ u v -
      NonlinearForm.integralForm vol d hd u v - FormPullback.variation vol mu (d u) (d v)) +
        boundedMass vol d e he hN _ _ _ _ _ u v) = _
  rw [boundedMass_apply, hmshift]
  linarith

include hk hk1 hmu hm hcs in
theorem weighted_mass_lower (u : V) : cs * (1 - k ^ 2) * MassWeak.mass vol e he u u ≤
    ∫ x, (cs * weight mu x) * e u x * e u x ∂vol := by
  have hi : Integrable (fun x => (e u x) ^ 2) vol := by
    simpa only [Real.norm_eq_abs, sq_abs] using (he u).integrable_norm_pow (by decide : 2 ≠ 0)
  rw [MassWeak.mass_diag, ← integral_const_mul]
  apply integral_mono_ae (hi.const_mul _)
    (MassCoefficient.integrable_product vol e he _ cs (weight_measurable vol mu hmu cs)
      (weight_bound vol mu k hk hk1 hm cs hcs) u u)
  filter_upwards [hm] with x hx
  have hs : ‖mu x‖ ^ 2 ≤ k ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (add_nonneg hk (norm_nonneg (mu x)))]
  have hm' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_left hs 1) hcs.le) (sq_nonneg (e u x))
  simpa only [weight, pow_two, mul_assoc] using hm'

theorem source_coercive (u : V) : coercivity k cs * ‖u‖ * ‖u‖ ≤ ⟪u, u⟫_ℝ + B u u := by
  rw [source_pairing, NonlinearForm.integralForm_diag, NonlinearForm.deformed_energy d mu k hk1 hm]
  have hE := (NonlinearEnergy.energy_bounds hk hk1 hmu hm (hd u)).1
  have hM := weighted_mass_lower vol e he mu k hk hk1 hmu hm cs hcs u
  have hq := mul_le_mul_of_nonneg_right (min_le_left ((1 - k) / (1 + k)) (cs * (1 - k ^ 2) / 2))
    (GradientForm.energy_nonneg vol (d u))
  have hm' := mul_le_mul_of_nonneg_right (min_le_right ((1 - k) / (1 + k)) (cs * (1 - k ^ 2) / 2))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (MassWeak.mass_nonneg vol e he u))
  calc
    _ = coercivity k cs * (GradientForm.energy vol (d u) + 2 * MassWeak.mass vol e he u u) := by rw [hN u]; ring
    _ ≤ _ := by unfold coercivity; nlinarith

def coerciveForm : CoerciveForm V := perturbedForm B (coercivity k cs) (coercivity_pos k cs hk hk1 hcs)
  (source_coercive vol d hd e he hN mu k hk hk1 hmu hm cs hcs)

local notation "F" => coerciveForm vol d hd e he hN mu k hk hk1 hmu hm cs hcs

theorem form_apply (u v : V) : (F).form u v =
    NonlinearForm.integralForm vol (NonlinearForm.deformedGradient d mu)
      (NonlinearForm.deformed_memLp d hd mu k hk hk1 hmu hm) u v +
        ∫ x, (cs * weight mu x) * e u x * e v x ∂vol := source_pairing vol d hd e he hN mu k hk hk1 hmu hm cs hcs u v

def solution (g : X → ℝ) (hg : MemLp g 2 vol) : V := (F).solve (MassWeak.load vol d e he hN g hg)

theorem solution_weak (g : X → ℝ) (hg : MemLp g 2 vol) (v : V) :
    NonlinearForm.integralForm vol (NonlinearForm.deformedGradient d mu)
        (NonlinearForm.deformed_memLp d hd mu k hk hk1 hmu hm)
        (solution vol d hd e he hN mu k hk hk1 hmu hm cs hcs g hg) v +
      ∫ x, (cs * weight mu x) * e (solution vol d hd e he hN mu k hk hk1 hmu hm cs hcs g hg) x * e v x ∂vol =
        ∫ x, g x * e v x ∂vol := by
  have h := (F).solve_weak (MassWeak.load vol d e he hN g hg) v
  rw [form_apply, MassWeak.load_apply] at h
  exact h

theorem inverse_bound : ‖(F).inverse‖ ≤ 1 / coercivity k cs := CoerciveForm.norm_inverse_le _

theorem residual_error (g : X → ℝ) (hg : MemLp g 2 vol) (trial : V) :
    ‖solution vol d hd e he hN mu k hk hk1 hmu hm cs hcs g hg - trial‖ ≤
      ‖MassWeak.load vol d e he hN g hg - (F).form trial‖ / coercivity k cs := CoerciveForm.residual_error_le _ _ _


include hN in
theorem baseline_pairing (g : X → ℝ) (hg : MemLp g 2 vol) (v : V) :
    ⟪MassWeak.solution vol d hd e he hN g hg, v⟫_ℝ = ∫ x, g x * e v x ∂vol := by
  rw [← MassWeak.shifted_pairing vol d hd e he hN, MassWeak.shifted_apply, MassWeak.mass_apply]
  exact MassWeak.solution_weak vol d hd e he hN g hg v

theorem baseline_riesz (g : X → ℝ) (hg : MemLp g 2 vol) :
    (InnerProductSpace.toDual ℝ V).symm (MassWeak.load vol d e he hN g hg) =
      MassWeak.solution vol d hd e he hN g hg := by
  apply ext_inner_right ℝ
  intro v
  rw [InnerProductSpace.toDual_symm_apply, MassWeak.load_apply, baseline_pairing vol d hd e he hN]

theorem solution_inverse_baseline (g : X → ℝ) (hg : MemLp g 2 vol) :
    solution vol d hd e he hN mu k hk hk1 hmu hm cs hcs g hg =
      (F).inverse (MassWeak.solution vol d hd e he hN g hg) := by
  unfold solution CoerciveForm.solve
  rw [baseline_riesz vol d hd e he hN]

theorem second_order_operator : (F).inverse = ContinuousLinearMap.id ℝ V - representative B +
    (representative B).comp ((F).inverse.comp (representative B)) :=
  Bolza.second_order_operator B (coercivity k cs) (coercivity_pos k cs hk hk1 hcs)
    (source_coercive vol d hd e he hN mu k hk hk1 hmu hm cs hcs)

/-- The source integral identity for arbitrary actual L² loads f and g.
The intended g=|mu|² and f=(1-|mu|²)W must satisfy these load hypotheses. -/
theorem integral_resolvent (f g : X → ℝ) (hf : MemLp f 2 vol) (hg : MemLp g 2 vol) :
    (∫ x, f x * e (solution vol d hd e he hN mu k hk hk1 hmu hm cs hcs g hg) x ∂vol) =
      (∫ x, f x * e (MassWeak.solution vol d hd e he hN g hg) x ∂vol) -
        B (MassWeak.solution vol d hd e he hN g hg) (MassWeak.solution vol d hd e he hN f hf) +
        ⟪representative B (MassWeak.solution vol d hd e he hN f hf),
          (F).inverse (representative B (MassWeak.solution vol d hd e he hN g hg))⟫_ℝ := by
  rw [← baseline_pairing vol d hd e he hN f hf, solution_inverse_baseline]
  have h := Bolza.resolvent_pairing B (coercivity k cs) (coercivity_pos k cs hk hk1 hcs)
    (source_coercive vol d hd e he hN mu k hk hk1 hmu hm cs hcs)
    (perturbation_symm vol d hd e he hN mu k hk hk1 hmu hm cs hcs)
    (MassWeak.solution vol d hd e he hN f hf) (MassWeak.solution vol d hd e he hN g hg)
  change ⟪MassWeak.solution vol d hd e he hN f hf,
    (F).inverse (MassWeak.solution vol d hd e he hN g hg)⟫_ℝ =
      ⟪MassWeak.solution vol d hd e he hN f hf, MassWeak.solution vol d hd e he hN g hg⟫_ℝ -
        B (MassWeak.solution vol d hd e he hN g hg) (MassWeak.solution vol d hd e he hN f hf) +
        ⟪representative B (MassWeak.solution vol d hd e he hN f hf),
          (F).inverse (representative B (MassWeak.solution vol d hd e he hN g hg))⟫_ℝ at h
  rw [baseline_pairing vol d hd e he hN f hf, baseline_pairing vol d hd e he hN f hf] at h
  rw [baseline_pairing vol d hd e he hN f hf]
  exact h

theorem integral_error_dual (f g : X → ℝ) (hf : MemLp f 2 vol) (hg : MemLp g 2 vol) :
    |(∫ x, f x * e (solution vol d hd e he hN mu k hk hk1 hmu hm cs hcs g hg) x ∂vol) -
      ((∫ x, f x * e (MassWeak.solution vol d hd e he hN g hg) x ∂vol) -
        B (MassWeak.solution vol d hd e he hN g hg) (MassWeak.solution vol d hd e he hN f hf))| ≤
      ‖B (MassWeak.solution vol d hd e he hN f hf)‖ * ‖B (MassWeak.solution vol d hd e he hN g hg)‖ /
        coercivity k cs := by
  have h := Bolza.pairing_error_dual_le B (coercivity k cs) (coercivity_pos k cs hk hk1 hcs)
    (source_coercive vol d hd e he hN mu k hk hk1 hmu hm cs hcs)
    (perturbation_symm vol d hd e he hN mu k hk hk1 hmu hm cs hcs)
    (MassWeak.solution vol d hd e he hN f hf) (MassWeak.solution vol d hd e he hN g hg)
  change |⟪MassWeak.solution vol d hd e he hN f hf,
    (F).inverse (MassWeak.solution vol d hd e he hN g hg)⟫_ℝ - _| ≤ _ at h
  rw [← solution_inverse_baseline vol d hd e he hN mu k hk hk1 hmu hm cs hcs g hg,
    baseline_pairing vol d hd e he hN, baseline_pairing vol d hd e he hN] at h
  exact h

include hN hcs in
theorem existsUnique_weak (ell : StrongDual ℝ V) : ∃! u : V, ∀ v,
    NonlinearForm.integralForm vol (NonlinearForm.deformedGradient d mu)
      (NonlinearForm.deformed_memLp d hd mu k hk hk1 hmu hm) u v +
        (∫ x, (cs * weight mu x) * e u x * e v x ∂vol) = ell v := by
  obtain ⟨u, hu, huniq⟩ := (F).existsUnique_weak ell
  refine ⟨u, ?_, ?_⟩
  · intro v
    exact (form_apply vol d hd e he hN mu k hk hk1 hmu hm cs hcs u v).symm.trans (hu v)
  · intro z hz
    apply huniq z
    intro v
    exact (form_apply vol d hd e he hN mu k hk hk1 hmu hm cs hcs z v).trans (hz v)

end Bolza.KernelForm
