/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.FormPullback
public import Bolza.BilinearTransfer
public import Bolza.Perturbation
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

@[expose] public section
noncomputable section
namespace Bolza.GradientForm
open Complex MeasureTheory
open scoped ENNReal ComplexConjugate

variable {X V : Type*} [MeasurableSpace X] [AddCommGroup V] [Module ℝ V]

/-- Real orthonormal directional coefficients give f_z/sqrt(rho). Identifying
Dx,Dy with weak derivatives on the surface is a separate geometric obligation. -/
def normalizedGradient (Dx Dy : V →ₗ[ℝ] (X → ℝ)) : V →ₗ[ℝ] (X → ℂ) where
  toFun u x := (1 / 2 : ℂ) * ((Dx u x : ℂ) - I * (Dy u x : ℂ))
  map_add' u v := by
    ext x
    simp only [map_add, Pi.add_apply, Complex.ofReal_add]
    ring
  map_smul' r u := by
    ext x
    simp [Complex.real_smul, mul_sub, mul_assoc, mul_left_comm, mul_comm]

theorem normalizedGradient_memLp (vol : Measure X) (Dx Dy : V →ₗ[ℝ] (X → ℝ))
    (hx : ∀ u, MemLp (Dx u) 2 vol) (hy : ∀ u, MemLp (Dy u) 2 vol) (u : V) :
    MemLp (normalizedGradient Dx Dy u) 2 vol := by
  exact ((hx u).ofReal.sub ((hy u).ofReal.const_mul I)).const_mul (1 / 2)

theorem normalizedGradient_norm_sq (Dx Dy : V →ₗ[ℝ] (X → ℝ)) (u : V) (x : X) :
    4 * ‖normalizedGradient Dx Dy u x‖ ^ 2 = (Dx u x) ^ 2 + (Dy u x) ^ 2 := by
  change 4 * ‖(1 / 2 : ℂ) * ((Dx u x : ℂ) - I * (Dy u x : ℂ))‖ ^ 2 = _
  rw [norm_mul, mul_pow, Complex.sq_norm ((Dx u x : ℂ) - I * (Dy u x : ℂ)),
    Complex.normSq_apply]
  norm_num [Complex.mul_re, Complex.mul_im]
  <;> ring

/-- Dirichlet normalization for a=f_z/sqrt(rho) and vol=dA. -/
def energy (vol : Measure X) (a : X → ℂ) : ℝ := 4 * ∫ x, ‖a x‖ ^ 2 ∂vol

theorem energy_nonneg (vol : Measure X) (a : X → ℂ) : 0 ≤ energy vol a := by
  exact mul_nonneg (by norm_num) (integral_nonneg (fun x => sq_nonneg _))

theorem energy_normalizedGradient (vol : Measure X) (Dx Dy : V →ₗ[ℝ] (X → ℝ)) (u : V) :
    energy vol (normalizedGradient Dx Dy u) =
      ∫ x, (Dx u x) ^ 2 + (Dy u x) ^ 2 ∂vol := by
  rw [energy, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (normalizedGradient_norm_sq Dx Dy u))

/-- No finite-volume assumption is needed: L² times L² is L¹, and L∞ times
L¹ is L¹. This supplies the integrability previously required by form. -/
theorem variation_integrable {vol : Measure X} {mu a b : X → ℂ} {k : ℝ}
    (hmu : AEStronglyMeasurable mu vol) (hbound : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k)
    (ha : MemLp a 2 vol) (hb : MemLp b 2 vol) :
    Integrable (fun x => (mu x * a x * b x).re) vol := by
  have hm : MemLp mu ∞ vol := memLp_top_of_bound hmu k hbound
  have hab : Integrable (a * b) vol := ha.integrable_mul hb
  have hprod : Integrable (mu * (a * b)) vol := hab.mul_of_top_right hm
  simpa only [Function.comp_apply, Complex.reCLM_apply, Pi.mul_apply, mul_assoc] using
    Complex.reCLM.integrable_comp hprod

theorem variation_le_L2 {vol : Measure X} {mu a b : X → ℂ} {k : ℝ}
    (hk : 0 ≤ k) (hmu : AEStronglyMeasurable mu vol)
    (hbound : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k) (ha : MemLp a 2 vol) (hb : MemLp b 2 vol) :
    |FormPullback.variation vol mu a b| ≤
      8 * k * Real.sqrt (∫ x, ‖a x‖ ^ 2 ∂vol) * Real.sqrt (∫ x, ‖b x‖ ^ 2 ∂vol) := by
  have hab : Integrable (fun x => ‖a x‖ * ‖b x‖) vol := ha.norm.integrable_mul hb.norm
  have hi : |∫ x, (mu x * a x * b x).re ∂vol| ≤
      k * ∫ x, ‖a x‖ * ‖b x‖ ∂vol := by
    rw [← integral_const_mul]
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (hab.const_mul k)
    filter_upwards [hbound] with x hx
    calc
      ‖(mu x * a x * b x).re‖ ≤ ‖mu x * a x * b x‖ := by
        simpa only [Real.norm_eq_abs] using Complex.abs_re_le_norm (mu x * a x * b x)
      _ = ‖mu x‖ * (‖a x‖ * ‖b x‖) := by rw [norm_mul, norm_mul]; ring
      _ ≤ k * (‖a x‖ * ‖b x‖) :=
        mul_le_mul_of_nonneg_right hx (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have ha' : MemLp a (ENNReal.ofReal (2 : ℝ)) vol := by simpa using ha
  have hb' : MemLp b (ENNReal.ofReal (2 : ℝ)) vol := by simpa using hb
  have hcs : (∫ x, ‖a x‖ * ‖b x‖ ∂vol) ≤
      Real.sqrt (∫ x, ‖a x‖ ^ 2 ∂vol) * Real.sqrt (∫ x, ‖b x‖ ^ 2 ∂vol) := by
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using
      integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two ha' hb'
  unfold FormPullback.variation
  rw [abs_mul]
  rw [show |(-8 : ℝ)| = 8 by norm_num]
  nlinarith [mul_le_mul_of_nonneg_left hcs hk]

theorem variation_le_energy {vol : Measure X} {mu a b : X → ℂ} {k : ℝ}
    (hk : 0 ≤ k) (hmu : AEStronglyMeasurable mu vol)
    (hbound : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k) (ha : MemLp a 2 vol) (hb : MemLp b 2 vol) :
    |FormPullback.variation vol mu a b| ≤
      (2 * k) * Real.sqrt (energy vol a) * Real.sqrt (energy vol b) := by
  have h := variation_le_L2 hk hmu hbound ha hb
  have hs (f : X → ℂ) : Real.sqrt (energy vol f) = 2 * Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂vol) := by
    rw [energy, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hs a, hs b]
  nlinarith

/-- The actual integral form, with integrability derived from L²/L∞ data. -/
def l2Form (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ))
    (hd : ∀ u, MemLp (d u) 2 vol) (mu : X → ℂ) (k : ℝ)
    (hmu : AEStronglyMeasurable mu vol) (hbound : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  FormPullback.form vol d mu (fun u v => variation_integrable hmu hbound (hd u) (hd v))

theorem form_energy_domination (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ))
    (hd : ∀ u, MemLp (d u) 2 vol) (mu : X → ℂ) (k : ℝ) (hk : 0 ≤ k)
    (hmu : AEStronglyMeasurable mu vol) (hbound : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k)
    (q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hq : ∀ u, q u u = energy vol (d u)) (u v : V) :
    |l2Form vol d hd mu k hmu hbound u v| ≤
      (2 * k) * Real.sqrt (q u u) * Real.sqrt (q v v) := by
  rw [hq u, hq v]
  exact variation_le_energy hk hmu hbound (hd u) (hd v)

/-- Supplies B's signed-form domination constant from the integral formula;
the energy identification hq remains an explicit surface-domain adapter. -/
theorem form_transfer (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ))
    (hd : ∀ u, MemLp (d u) 2 vol) (mu : X → ℂ) (k : ℝ) (hk : 0 ≤ k)
    (hmu : AEStronglyMeasurable mu vol) (hbound : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k)
    (q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hq : ∀ u, q u u = energy vol (d u))
    (u v u' v' : V) (Eu Ev : ℝ)
    (hEu : q (u' - u) (u' - u) ≤ Eu) (hEv : q (v' - v) (v' - v) ≤ Ev) :
    |l2Form vol d hd mu k hmu hbound u' v' - l2Form vol d hd mu k hmu hbound u v| ≤
      (2 * k) * (Real.sqrt Eu * Real.sqrt (q v v) + Real.sqrt (q u u) * Real.sqrt Ev +
        Real.sqrt Eu * Real.sqrt Ev) :=
  BilinearTransfer.transfer_of_energy_le q (l2Form vol d hd mu k hmu hbound)
    (2 * k) (mul_nonneg (by norm_num) hk)
    (form_energy_domination vol d hd mu k hk hmu hbound q hq) u v u' v' Eu Ev hEu hEv

def realDirection : ℝ →ₗ[ℝ] (ℝ → ℝ) where
  toFun u _ := u
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem scalar_gradient_memLp (u : ℝ) :
    MemLp (normalizedGradient realDirection 0 u) 2 (Measure.dirac (0 : ℝ)) := by
  apply normalizedGradient_memLp
  · intro v
    exact memLp_const v
  · intro v
    exact memLp_const 0

theorem scalar_energy (u : ℝ) :
    energy (Measure.dirac (0 : ℝ)) (normalizedGradient realDirection 0 u) = u ^ 2 := by
  rw [energy_normalizedGradient]
  simp [realDirection]

def scalarForm : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ :=
  l2Form (Measure.dirac (0 : ℝ)) (normalizedGradient realDirection 0)
    scalar_gradient_memLp (fun _ => 1) 1 aestronglyMeasurable_const
    (Filter.Eventually.of_forall (fun _ => by simp))

theorem scalar_form (u v : ℝ) : scalarForm u v = -2 * u * v := by
  change FormPullback.variation (Measure.dirac (0 : ℝ)) (fun _ => 1)
    (normalizedGradient realDirection 0 u) (normalizedGradient realDirection 0 v) = _
  simp [FormPullback.variation, normalizedGradient, realDirection, Complex.mul_re]
  <;> ring

/-- The nonzero model attains the constant 2 and uses the actual half-gradient,
L²-derived integral form, and Dirichlet normalization together. -/
theorem scalar_sharp : |scalarForm 1 1| =
    2 * Real.sqrt (energy (Measure.dirac (0 : ℝ)) (normalizedGradient realDirection 0 1)) *
      Real.sqrt (energy (Measure.dirac (0 : ℝ)) (normalizedGradient realDirection 0 1)) := by
  rw [scalar_form, scalar_energy]
  norm_num

theorem scalar_transfer (u v u' v' : ℝ) :
    |scalarForm u' v' - scalarForm u v| ≤ 2 *
      (Real.sqrt ((u' - u) ^ 2) * Real.sqrt (v ^ 2) +
        Real.sqrt (u ^ 2) * Real.sqrt ((v' - v) ^ 2) +
        Real.sqrt ((u' - u) ^ 2) * Real.sqrt ((v' - v) ^ 2)) := by
  have hq (w : ℝ) : BilinearTransfer.scalarEnergy w w =
      energy (Measure.dirac (0 : ℝ)) (normalizedGradient realDirection 0 w) := by
    rw [scalar_energy]
    change w * w = w ^ 2
    ring
  have h := form_transfer (Measure.dirac (0 : ℝ)) (normalizedGradient realDirection 0)
    scalar_gradient_memLp (fun _ => 1) 1 zero_le_one aestronglyMeasurable_const
    (Filter.Eventually.of_forall (fun _ => by simp)) BilinearTransfer.scalarEnergy hq
    u v u' v' ((u' - u) ^ 2) ((v' - v) ^ 2)
    (by change (u' - u) * (u' - u) ≤ _; nlinarith)
    (by change (v' - v) * (v' - v) ≤ _; nlinarith)
  simp only [mul_one] at h
  change |scalarForm u' v' - scalarForm u v| ≤ 2 * (Real.sqrt ((u' - u) ^ 2) *
    Real.sqrt (v * v) + Real.sqrt (u * u) * Real.sqrt ((v' - v) ^ 2) +
    Real.sqrt ((u' - u) ^ 2) * Real.sqrt ((v' - v) ^ 2)) at h
  simpa only [← pow_two] using h

end Bolza.GradientForm


namespace Bolza.GradientForm
open Complex MeasureTheory
open scoped ENNReal
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
variable (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ)) (hd : ∀ u, MemLp (d u) 2 vol)
  (mu : X → ℂ) (k : ℝ) (hk : 0 ≤ k) (hmu : AEStronglyMeasurable mu vol)
  (hbound : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k) (hE : ∀ u, energy vol (d u) ≤ ‖u‖ ^ 2)

include hk hE in
/-- This is boundedness on the chosen form norm, not on the function L² norm.
The surface adapter must supply its Dirichlet-energy comparison hE. -/
theorem norm_domination (u v : V) :
    |l2Form vol d hd mu k hmu hbound u v| ≤ (2 * k) * ‖u‖ * ‖v‖ := by
  have hu : Real.sqrt (energy vol (d u)) ≤ ‖u‖ := by
    simpa only [Real.sqrt_sq_eq_abs, abs_norm] using Real.sqrt_le_sqrt (hE u)
  have hv : Real.sqrt (energy vol (d v)) ≤ ‖v‖ := by
    simpa only [Real.sqrt_sq_eq_abs, abs_norm] using Real.sqrt_le_sqrt (hE v)
  exact (variation_le_energy hk hmu hbound (hd u) (hd v)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hu (mul_nonneg (by norm_num) hk)) hv
      (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hk) (norm_nonneg _)))

def boundedForm : V →L[ℝ] V →L[ℝ] ℝ :=
  (l2Form vol d hd mu k hmu hbound).mkContinuous₂ (2 * k)
    (fun u v => by simpa only [Real.norm_eq_abs] using
      norm_domination vol d hd mu k hk hmu hbound hE u v)

theorem boundedForm_apply (u v : V) :
    boundedForm vol d hd mu k hk hmu hbound hE u v =
      FormPullback.variation vol mu (d u) (d v) := rfl

theorem norm_boundedForm_le : ‖boundedForm vol d hd mu k hk hmu hbound hE‖ ≤ 2 * k :=
  LinearMap.mkContinuous₂_norm_le _ (mul_nonneg (by norm_num) hk) _

theorem boundedForm_symm (u v : V) :
    boundedForm vol d hd mu k hk hmu hbound hE u v =
      boundedForm vol d hd mu k hk hmu hbound hE v u :=
  FormPullback.variation_symm vol mu (d u) (d v)

end Bolza.GradientForm

namespace Bolza.GradientForm
open Complex MeasureTheory
open scoped ENNReal InnerProductSpace
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [CompleteSpace V]
variable (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ)) (hd : ∀ u, MemLp (d u) 2 vol)
  (mu : X → ℂ) (k : ℝ) (hk : 0 ≤ k) (hmu : AEStronglyMeasurable mu vol)
  (hbound : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k) (hE : ∀ u, energy vol (d u) ≤ ‖u‖ ^ 2)

theorem linearized_coercive (u : V) :
    (1 - 2 * k) * ‖u‖ * ‖u‖ ≤
      ⟪u, u⟫_ℝ + boundedForm vol d hd mu k hk hmu hbound hE u u := by
  have h : |boundedForm vol d hd mu k hk hmu hbound hE u u| ≤ (2 * k) * ‖u‖ * ‖u‖ :=
    norm_domination vol d hd mu k hk hmu hbound hE u u
  have hl := (abs_le.mp h).1
  rw [real_inner_self_eq_norm_sq]
  nlinarith

/-- A's coercive inverse for the reference form plus the constructed first
variation. This does not identify the full nonlinear perturbed surface form. -/
def linearizedForm (hsmall : k < 1 / 2) : CoerciveForm V :=
  perturbedForm (boundedForm vol d hd mu k hk hmu hbound hE) (1 - 2 * k)
    (by linarith) (linearized_coercive vol d hd mu k hk hmu hbound hE)

theorem linearized_inverse_bound (hsmall : k < 1 / 2) :
    ‖(linearizedForm vol d hd mu k hk hmu hbound hE hsmall).inverse‖ ≤ 1 / (1 - 2 * k) :=
  CoerciveForm.norm_inverse_le _

/-- The checked A remainder now applies to an actual gradient integral form.
Its coercivity and boundedness are derived above, with no assumed inverse. -/
theorem linearized_pairing_error (hsmall : k < 1 / 2) (chi psi : V) :
    |⟪chi, (linearizedForm vol d hd mu k hk hmu hbound hE hsmall).inverse psi⟫_ℝ -
      (⟪chi, psi⟫_ℝ - FormPullback.variation vol mu (d psi) (d chi))| ≤
        (2 * k) ^ 2 * ‖chi‖ * ‖psi‖ / (1 - 2 * k) := by
  let B := boundedForm vol d hd mu k hk hmu hbound hE
  have hn (u : V) : ‖B u‖ ≤ (2 * k) * ‖u‖ :=
    (B.le_opNorm u).trans (mul_le_mul_of_nonneg_right
      (norm_boundedForm_le vol d hd mu k hk hmu hbound hE) (norm_nonneg _))
  have h := pairing_error_dual_le B (1 - 2 * k) (by linarith)
    (linearized_coercive vol d hd mu k hk hmu hbound hE)
    (boundedForm_symm vol d hd mu k hk hmu hbound hE) chi psi
  apply h.trans
  apply div_le_div_of_nonneg_right _ (by linarith)
  calc
    ‖B chi‖ * ‖B psi‖ ≤ ((2 * k) * ‖chi‖) * ((2 * k) * ‖psi‖) :=
      mul_le_mul (hn chi) (hn psi) (norm_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) hk) (norm_nonneg _))
    _ = _ := by ring

end Bolza.GradientForm

namespace Bolza.GradientForm
open Complex MeasureTheory
open scoped InnerProductSpace ENNReal

theorem scalar_energy_norm (u : ℝ) :
    energy (Measure.dirac (0 : ℝ)) (normalizedGradient realDirection 0 u) ≤ ‖u‖ ^ 2 := by
  rw [scalar_energy, Real.norm_eq_abs, sq_abs]

theorem quarter_bound : ∀ᵐ x ∂(Measure.dirac (0 : ℝ)), ‖(1 / 4 : ℂ)‖ ≤ (1 / 4 : ℝ) :=
  Filter.Eventually.of_forall (fun _ => by norm_num [norm_div])

theorem quarter_integral (u v : ℝ) :
    FormPullback.variation (Measure.dirac (0 : ℝ)) (fun _ => (1 / 4 : ℂ))
      (normalizedGradient realDirection 0 u) (normalizedGradient realDirection 0 v) =
        -u * v / 2 := by
  simp [FormPullback.variation, normalizedGradient, realDirection, Complex.mul_re]
  <;> ring

def quarterForm : CoerciveForm ℝ :=
  linearizedForm (Measure.dirac (0 : ℝ)) (normalizedGradient realDirection 0)
    scalar_gradient_memLp (fun _ => (1 / 4 : ℂ)) (1 / 4) (by norm_num)
    aestronglyMeasurable_const quarter_bound scalar_energy_norm (by norm_num)

theorem quarter_operator (u : ℝ) : quarterForm.operator u = u / 2 := by
  have h := quarterForm.operator_inner u (1 : ℝ)
  change ⟪quarterForm.operator u, (1 : ℝ)⟫_ℝ = ⟪u, (1 : ℝ)⟫_ℝ +
    FormPullback.variation (Measure.dirac (0 : ℝ)) (fun _ => (1 / 4 : ℂ))
      (normalizedGradient realDirection 0 u) (normalizedGradient realDirection 0 1) at h
  rw [quarter_integral] at h
  simp only [Real.inner_apply, mul_one] at h
  linarith

theorem quarter_inverse (u : ℝ) : quarterForm.inverse u = 2 * u := by
  have h := quarterForm.operator_inverse u
  rw [quarter_operator] at h
  linarith

/-- Nonzero linearized inverse and a sharp nonzero A remainder, using the
constructed gradient integral rather than an independent scalar form. -/
theorem quarter_sharp :
    |⟪(1 : ℝ), quarterForm.inverse 1⟫_ℝ -
      (⟪(1 : ℝ), (1 : ℝ)⟫_ℝ - FormPullback.variation (Measure.dirac (0 : ℝ))
        (fun _ => (1 / 4 : ℂ)) (normalizedGradient realDirection 0 1)
          (normalizedGradient realDirection 0 1))| =
      (2 * (1 / 4 : ℝ)) ^ 2 / (1 - 2 * (1 / 4 : ℝ)) := by
  rw [quarter_inverse, quarter_integral]
  norm_num [Real.inner_apply]

end Bolza.GradientForm
