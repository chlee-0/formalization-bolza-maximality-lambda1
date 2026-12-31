/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NonlinearRemainder

@[expose] public section
noncomputable section
namespace Bolza.FullResolvent
open Complex MeasureTheory
open scoped ENNReal InnerProductSpace
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [CompleteSpace V]
variable (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ)) (hd : ∀ u, MemLp (d u) 2 vol)
  (mu : X → ℂ) (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
  (hmu : AEStronglyMeasurable mu vol) (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k)
  (hE : ∀ u, GradientForm.energy vol (d u) = ‖u‖ ^ 2)

include hE in
/-- Identification of the reference pairing in the chosen Dirichlet norm.
This norm is used only for A, not imposed on B's ambient L² space. -/
theorem reference_pairing (u v : V) : NonlinearForm.integralForm vol d hd u v = ⟪u, v⟫_ℝ := by
  have h := (NonlinearForm.integralForm_diag vol d hd (u + v)).trans (hE (u + v))
  simp only [map_add, LinearMap.add_apply] at h
  rw [NonlinearForm.integralForm_diag, NonlinearForm.integralForm_diag, hE u, hE v,
    NonlinearForm.integralForm_symm vol d hd v u, norm_add_sq_real] at h
  linarith

def remainderForm : V →L[ℝ] V →L[ℝ] ℝ :=
  (NonlinearRemainder.form vol d hd mu k hk hk1 hmu hm).mkContinuous₂
    (NonlinearRemainder.constant k) (fun u v => by
      have h := NonlinearRemainder.form_domination vol d hd mu k hk hk1 hmu hm u v
      simpa only [Real.norm_eq_abs, hE u, hE v, Real.sqrt_sq_eq_abs, abs_norm] using h)

theorem remainderForm_apply (u v : V) :
    remainderForm vol d hd mu k hk hk1 hmu hm hE u v =
      NonlinearRemainder.form vol d hd mu k hk hk1 hmu hm u v := rfl

theorem remainderForm_norm_le : ‖remainderForm vol d hd mu k hk hk1 hmu hm hE‖ ≤
    NonlinearRemainder.constant k := by
  unfold remainderForm
  exact LinearMap.mkContinuous₂_norm_le _ (NonlinearRemainder.constant_nonneg k hk1) _

theorem remainderForm_eq : remainderForm vol d hd mu k hk hk1 hmu hm hE =
    NonlinearForm.fullForm vol d hd mu k hk hk1 hmu hm hE - referenceForm -
      GradientForm.boundedForm vol d hd mu k hk hmu hm (fun u => (hE u).le) := by
  ext u v
  change NonlinearForm.integralForm vol (NonlinearForm.deformedGradient d mu) _ u v -
      NonlinearForm.integralForm vol d hd u v - FormPullback.variation vol mu (d u) (d v) =
    NonlinearForm.integralForm vol (NonlinearForm.deformedGradient d mu) _ u v -
      ⟪u, v⟫_ℝ - FormPullback.variation vol mu (d u) (d v)
  rw [reference_pairing vol d hd hE u v]

def perturbation : V →L[ℝ] V →L[ℝ] ℝ :=
  NonlinearForm.fullForm vol d hd mu k hk hk1 hmu hm hE - referenceForm

theorem perturbation_decomposition : perturbation vol d hd mu k hk hk1 hmu hm hE =
    GradientForm.boundedForm vol d hd mu k hk hmu hm (fun u => (hE u).le) +
      remainderForm vol d hd mu k hk hk1 hmu hm hE := by
  rw [remainderForm_eq]
  unfold perturbation
  abel

theorem perturbation_symm (u v : V) :
    perturbation vol d hd mu k hk hk1 hmu hm hE u v =
      perturbation vol d hd mu k hk hk1 hmu hm hE v u := by
  change NonlinearForm.fullForm vol d hd mu k hk hk1 hmu hm hE u v - ⟪u, v⟫_ℝ =
    NonlinearForm.fullForm vol d hd mu k hk hk1 hmu hm hE v u - ⟪v, u⟫_ℝ
  rw [NonlinearForm.fullForm_symm vol d hd mu k hk hk1 hmu hm hE u v, real_inner_comm u v]

theorem perturbation_norm_le : ‖perturbation vol d hd mu k hk hk1 hmu hm hE‖ ≤ 2 * k / (1 - k) := by
  rw [perturbation_decomposition]
  calc
    _ ≤ ‖GradientForm.boundedForm vol d hd mu k hk hmu hm (fun u => (hE u).le)‖ +
        ‖remainderForm vol d hd mu k hk hk1 hmu hm hE‖ := ContinuousLinearMap.opNorm_add_le
          (GradientForm.boundedForm vol d hd mu k hk hmu hm (fun u => (hE u).le))
          (remainderForm vol d hd mu k hk hk1 hmu hm hE)
    _ ≤ 2 * k + NonlinearRemainder.constant k :=
      add_le_add (GradientForm.norm_boundedForm_le vol d hd mu k hk hmu hm (fun u => (hE u).le))
        (remainderForm_norm_le vol d hd mu k hk hk1 hmu hm hE)
    _ = _ := by unfold NonlinearRemainder.constant; field_simp [ne_of_gt (sub_pos.mpr hk1)]; ring

local notation "F" => NonlinearForm.coerciveForm vol d hd mu k hk hk1 hmu hm hE
local notation "B" => perturbation vol d hd mu k hk hk1 hmu hm hE
local notation "T" => representative B

theorem perturbation_coercive (u : V) :
    ((1 - k) / (1 + k)) * ‖u‖ * ‖u‖ ≤ ⟪u, u⟫_ℝ + B u u := by
  change ((1 - k) / (1 + k)) * ‖u‖ * ‖u‖ ≤ ⟪u, u⟫_ℝ +
    (NonlinearForm.fullForm vol d hd mu k hk hk1 hmu hm hE u u - ⟪u, u⟫_ℝ)
  linarith [NonlinearForm.fullForm_coercive vol d hd mu k hk hk1 hmu hm hE u]

def asPerturbed : CoerciveForm V :=
  perturbedForm B ((1 - k) / (1 + k)) (div_pos (by linarith) (by linarith))
    (perturbation_coercive vol d hd mu k hk hk1 hmu hm hE)

local notation "G" => asPerturbed vol d hd mu k hk hk1 hmu hm hE

theorem asPerturbed_operator (u : V) : (G).operator u = (F).operator u := by
  apply ext_inner_right ℝ
  intro v
  simp only [CoerciveForm.operator_inner]
  change ⟪u, v⟫_ℝ + (NonlinearForm.fullForm vol d hd mu k hk hk1 hmu hm hE u v - ⟪u, v⟫_ℝ) =
    NonlinearForm.fullForm vol d hd mu k hk hk1 hmu hm hE u v
  ring

theorem asPerturbed_inverse : (G).inverse = (F).inverse := by
  ext u
  calc
    (G).inverse u = (F).inverse ((F).operator ((G).inverse u)) := ((F).inverse_operator _).symm
    _ = (F).inverse u := by rw [← asPerturbed_operator vol d hd mu k hk hk1 hmu hm hE, (G).operator_inverse]

/-- The operator order is inherited from the checked A identity for the full
nonlinear form. No inverse or Neumann-smallness hypothesis is introduced. -/
theorem second_order_operator : (F).inverse = ContinuousLinearMap.id ℝ V - T + (T).comp ((F).inverse.comp T) := by
  have h := Bolza.second_order_operator B ((1 - k) / (1 + k))
    (div_pos (by linarith) (by linarith)) (perturbation_coercive vol d hd mu k hk hk1 hmu hm hE)
  change (G).inverse = ContinuousLinearMap.id ℝ V - T + (T).comp ((G).inverse.comp T) at h
  simpa only [asPerturbed_inverse] using h

theorem resolvent_pairing (chi psi : V) :
    ⟪chi, (F).inverse psi⟫_ℝ = ⟪chi, psi⟫_ℝ - B psi chi + ⟪T chi, (F).inverse (T psi)⟫_ℝ := by
  have h := Bolza.resolvent_pairing B ((1 - k) / (1 + k))
    (div_pos (by linarith) (by linarith)) (perturbation_coercive vol d hd mu k hk hk1 hmu hm hE)
    (perturbation_symm vol d hd mu k hk hk1 hmu hm hE) chi psi
  change ⟪chi, (G).inverse psi⟫_ℝ = ⟪chi, psi⟫_ℝ - B psi chi + ⟪T chi, (G).inverse (T psi)⟫_ℝ at h
  simpa only [asPerturbed_inverse] using h

theorem pairing_error_dual (chi psi : V) :
    |⟪chi, (F).inverse psi⟫_ℝ - (⟪chi, psi⟫_ℝ - B psi chi)| ≤
      ‖B chi‖ * ‖B psi‖ / ((1 - k) / (1 + k)) := by
  have h := Bolza.pairing_error_dual_le B ((1 - k) / (1 + k))
    (div_pos (by linarith) (by linarith)) (perturbation_coercive vol d hd mu k hk hk1 hmu hm hE)
    (perturbation_symm vol d hd mu k hk hk1 hmu hm hE) chi psi
  change |⟪chi, (G).inverse psi⟫_ℝ - (⟪chi, psi⟫_ℝ - B psi chi)| ≤ _ at h
  simpa only [asPerturbed_inverse] using h

theorem pairing_error_norm (chi psi : V) :
    |⟪chi, (F).inverse psi⟫_ℝ - (⟪chi, psi⟫_ℝ - B psi chi)| ≤
      (2 * k / (1 - k)) ^ 2 * ‖chi‖ * ‖psi‖ / ((1 - k) / (1 + k)) := by
  have hn (u : V) : ‖B u‖ ≤ (2 * k / (1 - k)) * ‖u‖ :=
    ((B).le_opNorm u).trans (mul_le_mul_of_nonneg_right
      (perturbation_norm_le vol d hd mu k hk hk1 hmu hm hE) (norm_nonneg _))
  apply (pairing_error_dual vol d hd mu k hk hk1 hmu hm hE chi psi).trans
  apply div_le_div_of_nonneg_right _ (div_nonneg (by linarith) (by linarith))
  calc
    _ ≤ ((2 * k / (1 - k)) * ‖chi‖) * ((2 * k / (1 - k)) * ‖psi‖) :=
      mul_le_mul (hn chi) (hn psi) (norm_nonneg _)
        (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hk) (by linarith)) (norm_nonneg _))
    _ = _ := by ring

theorem first_order_pairing_error (chi psi : V) :
    |⟪chi, (F).inverse psi⟫_ℝ - (⟪chi, psi⟫_ℝ - FormPullback.variation vol mu (d psi) (d chi))| ≤
      (NonlinearRemainder.constant k + (2 * k / (1 - k)) ^ 2 / ((1 - k) / (1 + k))) * ‖chi‖ * ‖psi‖ := by
  have he : ⟪chi, (F).inverse psi⟫_ℝ - (⟪chi, psi⟫_ℝ - FormPullback.variation vol mu (d psi) (d chi)) =
      (⟪chi, (F).inverse psi⟫_ℝ - (⟪chi, psi⟫_ℝ - B psi chi)) -
        remainderForm vol d hd mu k hk hk1 hmu hm hE psi chi := by
    rw [perturbation_decomposition]
    simp only [IsAddApply.add_apply, GradientForm.boundedForm_apply]
    ring
  have hr := NonlinearRemainder.form_domination vol d hd mu k hk hk1 hmu hm psi chi
  rw [hE psi, hE chi, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_norm, abs_norm] at hr
  calc
    _ ≤ |⟪chi, (F).inverse psi⟫_ℝ - (⟪chi, psi⟫_ℝ - B psi chi)| +
        |remainderForm vol d hd mu k hk hk1 hmu hm hE psi chi| := by
      rw [he, sub_eq_add_neg]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    _ ≤ (2 * k / (1 - k)) ^ 2 * ‖chi‖ * ‖psi‖ / ((1 - k) / (1 + k)) +
        NonlinearRemainder.constant k * ‖psi‖ * ‖chi‖ :=
      add_le_add (pairing_error_norm vol d hd mu k hk hk1 hmu hm hE chi psi) hr
    _ = _ := by ring

end Bolza.FullResolvent

namespace Bolza.FullResolvent
open MeasureTheory
open scoped InnerProductSpace

def modelPerturbation : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := NonlinearForm.threeQuarterForm.form - referenceForm

theorem model_perturbation_apply (u v : ℝ) : modelPerturbation u v = -6 * u * v / 7 := by
  change NonlinearForm.threeQuarterForm.form u v - ⟪u, v⟫_ℝ = _
  rw [NonlinearForm.threeQuarter_apply, Real.inner_apply]
  ring

theorem model_representative (u : ℝ) : representative modelPerturbation u = -6 * u / 7 := by
  have h := representative_inner modelPerturbation u (1 : ℝ)
  simpa only [Real.inner_apply, mul_one, model_perturbation_apply] using h

/-- Uses the actual full-form resolvent assembly at k=3/4. -/
theorem model_identity :
    ⟪(1 : ℝ), NonlinearForm.threeQuarterForm.inverse 1⟫_ℝ =
      ⟪(1 : ℝ), (1 : ℝ)⟫_ℝ - modelPerturbation 1 1 +
        ⟪representative modelPerturbation 1,
          NonlinearForm.threeQuarterForm.inverse (representative modelPerturbation 1)⟫_ℝ := by
  exact resolvent_pairing (Measure.dirac (0 : ℝ))
    (GradientForm.normalizedGradient GradientForm.realDirection 0) GradientForm.scalar_gradient_memLp
    (fun _ => (3 / 4 : ℂ)) (3 / 4) (by norm_num) (by norm_num) aestronglyMeasurable_const
    (Filter.Eventually.of_forall (fun _ => by norm_num [norm_div]))
    (fun u => by rw [GradientForm.scalar_energy, Real.norm_eq_abs, sq_abs]) 1 1

theorem model_remainder_value :
    ⟪representative modelPerturbation 1,
      NonlinearForm.threeQuarterForm.inverse (representative modelPerturbation 1)⟫_ℝ = 36 / 7 := by
  rw [NonlinearForm.threeQuarter_inverse, model_representative, Real.inner_apply]
  norm_num

theorem model_dual_sharp :
    |⟪representative modelPerturbation 1,
      NonlinearForm.threeQuarterForm.inverse (representative modelPerturbation 1)⟫_ℝ| =
      ‖modelPerturbation 1‖ * ‖modelPerturbation 1‖ / NonlinearForm.threeQuarterForm.c := by
  have hn : ‖modelPerturbation 1‖ = 6 / 7 := by
    rw [← norm_representative modelPerturbation 1, model_representative]
    norm_num
  simp only [model_remainder_value, hn]
  change |(36 / 7 : ℝ)| = (6 / 7 : ℝ) * (6 / 7 : ℝ) / ((1 - 3 / 4 : ℝ) / (1 + 3 / 4))
  norm_num

end Bolza.FullResolvent
