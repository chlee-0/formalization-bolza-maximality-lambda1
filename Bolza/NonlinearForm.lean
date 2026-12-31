/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NonlinearEnergy
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
noncomputable section
namespace Bolza.NonlinearForm
open Complex MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace
variable {X V : Type*} [MeasurableSpace X] [AddCommGroup V] [Module ℝ V]

/-- Real-linear deformation of gradient coefficients; the division is defined
everywhere, and positivity of its denominator is used almost everywhere. -/
def deformedGradient (d : V →ₗ[ℝ] (X → ℂ)) (mu : X → ℂ) : V →ₗ[ℝ] (X → ℂ) where
  toFun u x := (conj (d u x) - mu x * d u x) / (Real.sqrt (1 - ‖mu x‖ ^ 2) : ℂ)
  map_add' u v := by
    ext x
    simp only [map_add, Pi.add_apply, mul_add, add_sub_add_comm, add_div]
  map_smul' r u := by
    ext x
    simp [Complex.real_smul]
    <;> ring

theorem deformed_norm_sq (mu a : ℂ) (hm : ‖mu‖ < 1) :
    4 * ‖(conj a - mu * a) / (Real.sqrt (1 - ‖mu‖ ^ 2) : ℂ)‖ ^ 2 =
      NonlinearEnergy.density mu a := by
  have hd : 0 ≤ 1 - ‖mu‖ ^ 2 := by
    have h := mul_pos (sub_pos.mpr hm) (by linarith [norm_nonneg mu] : 0 < 1 + ‖mu‖)
    nlinarith
  rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hd]
  unfold NonlinearEnergy.density
  ring

theorem deformed_memLp {vol : Measure X} (d : V →ₗ[ℝ] (X → ℂ))
    (hd : ∀ u, MemLp (d u) 2 vol) (mu : X → ℂ) (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
    (hmu : AEStronglyMeasurable mu vol) (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k) (u : V) :
    MemLp (deformedGradient d mu u) 2 vol := by
  have hmeas : AEStronglyMeasurable (deformedGradient d mu u) vol := by
    have hdu := (hd u).aestronglyMeasurable.aemeasurable
    have hm' := hmu.aemeasurable
    have hden : AEMeasurable (fun x => (Real.sqrt (1 - ‖mu x‖ ^ 2) : ℂ)) vol := by
      simpa only [Function.comp_def] using
        Complex.continuous_ofReal.measurable.comp_aemeasurable
          (Real.continuous_sqrt.measurable.comp_aemeasurable
            ((aemeasurable_const (b := (1 : ℝ))).fun_sub (hm'.norm.pow_const (2 : ℕ))))
    have hnum := (Complex.continuous_conj.measurable.comp_aemeasurable hdu).fun_sub (hm'.fun_mul hdu)
    unfold deformedGradient
    simpa only [LinearMap.coe_mk, AddHom.coe_mk, Pi.div_apply, Pi.sub_apply,
      Pi.mul_apply, Function.comp_def] using
      (hnum.fun_div hden).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hmeas).mpr
  have h := (NonlinearEnergy.density_integrable hk hk1 hmu hm (hd u)).const_mul (1 / 4 : ℝ)
  apply h.congr
  filter_upwards [hm] with x hx
  have he := deformed_norm_sq (mu x) (d u x) (hx.trans_lt hk1)
  change (1 / 4 : ℝ) * NonlinearEnergy.density (mu x) (d u x) = ‖deformedGradient d mu u x‖ ^ 2
  change 4 * ‖deformedGradient d mu u x‖ ^ 2 = _ at he
  linarith

theorem deformed_energy {vol : Measure X} (d : V →ₗ[ℝ] (X → ℂ)) (mu : X → ℂ) (k : ℝ)
    (hk1 : k < 1) (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k) (u : V) :
    GradientForm.energy vol (deformedGradient d mu u) = NonlinearEnergy.energy vol mu (d u) := by
  rw [GradientForm.energy, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hm] with x hx
  exact deformed_norm_sq (mu x) (d u x) (hx.trans_lt hk1)

/-- Quotient-valued L² map: linearity reuses Mathlib's toLp operations. -/
def liftLp (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ)) (hd : ∀ u, MemLp (d u) 2 vol) :
    V →ₗ[ℝ] Lp ℂ 2 vol where
  toFun u := (hd u).toLp (d u)
  map_add' u v := by
    simp only [map_add]
    exact MemLp.toLp_add (hd u) (hd v)
  map_smul' r u := by
    simp only [map_smul]
    exact MemLp.toLp_const_smul r (hd u)

/-- The energy pairing is the pullback of the actual real L² inner product. -/
def integralForm (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ)) (hd : ∀ u, MemLp (d u) 2 vol) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => 4 * ⟪liftLp vol d hd u, liftLp vol d hd v⟫_ℝ)
    (by intro u v w; rw [map_add, inner_add_left]; ring)
    (by intro r u v; rw [map_smul]; simp [inner_smul_left]; ring)
    (by intro u v w; rw [map_add, inner_add_right]; ring)
    (by intro r u v; rw [map_smul]; simp [inner_smul_right]; ring)

theorem integralForm_diag (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ))
    (hd : ∀ u, MemLp (d u) 2 vol) (u : V) :
    integralForm vol d hd u u = GradientForm.energy vol (d u) := by
  change 4 * ⟪(hd u).toLp (d u), (hd u).toLp (d u)⟫_ℝ = _
  rw [L2.inner_def, GradientForm.energy]
  congr 1
  apply integral_congr_ae
  filter_upwards [(hd u).coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

theorem integralForm_apply (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ))
    (hd : ∀ u, MemLp (d u) 2 vol) (u v : V) :
    integralForm vol d hd u v = 4 * ∫ x, ⟪d u x, d v x⟫_ℝ ∂vol := by
  change 4 * ⟪(hd u).toLp (d u), (hd v).toLp (d v)⟫_ℝ = _
  rw [L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [(hd u).coeFn_toLp, (hd v).coeFn_toLp] with x hu hv
  rw [hu, hv]

/-- A pointwise truncation chain rule, rather than only a reference-energy
pairing, survives the actual nonlinear deformation. -/
theorem deformed_negative_pairing (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ))
    (mu : X → ℂ) (hdm : ∀ u, MemLp (deformedGradient d mu u) 2 vol)
    (values : V → X → ℝ) (u n : V)
    (hchain : ∀ᵐ x ∂vol, d n x = if values u x < 0 then d u x else 0) :
    integralForm vol (deformedGradient d mu) hdm u n =
      integralForm vol (deformedGradient d mu) hdm n n := by
  rw [integralForm_apply, integralForm_apply]
  congr 1
  apply integral_congr_ae
  filter_upwards [hchain] with x hx
  by_cases hn : values u x < 0
  · simp only [if_pos hn] at hx
    simp only [deformedGradient, LinearMap.coe_mk, AddHom.coe_mk, hx]
  · simp only [if_neg hn] at hx
    simp [deformedGradient, hx]

theorem integralForm_symm (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ))
    (hd : ∀ u, MemLp (d u) 2 vol) (u v : V) :
    integralForm vol d hd u v = integralForm vol d hd v u :=
  congrArg (fun r : ℝ => 4 * r) (real_inner_comm _ _)

theorem integralForm_cauchy (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ))
    (hd : ∀ u, MemLp (d u) 2 vol) (u v : V) :
    |integralForm vol d hd u v| ≤
      Real.sqrt (GradientForm.energy vol (d u)) * Real.sqrt (GradientForm.energy vol (d v)) := by
  have hs (w : V) : Real.sqrt (GradientForm.energy vol (d w)) = 2 * ‖liftLp vol d hd w‖ := by
    rw [← integralForm_diag vol d hd w]
    change Real.sqrt (4 * ⟪liftLp vol d hd w, liftLp vol d hd w⟫_ℝ) = _
    rw [real_inner_self_eq_norm_sq,
      show 4 * ‖liftLp vol d hd w‖ ^ 2 = (2 * ‖liftLp vol d hd w‖) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [hs u, hs v]
  change |4 * ⟪liftLp vol d hd u, liftLp vol d hd v⟫_ℝ| ≤ _
  rw [abs_mul, show |(4 : ℝ)| = 4 by norm_num]
  nlinarith [abs_real_inner_le_norm (liftLp vol d hd u) (liftLp vol d hd v)]

end Bolza.NonlinearForm


namespace Bolza.NonlinearForm
open Complex MeasureTheory
open scoped ENNReal InnerProductSpace
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem integralForm_bound (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ))
    (hd : ∀ u, MemLp (d u) 2 vol) (C : ℝ) (hC : 0 ≤ C)
    (hE : ∀ u, GradientForm.energy vol (d u) ≤ C * ‖u‖ ^ 2) (u v : V) :
    |integralForm vol d hd u v| ≤ C * ‖u‖ * ‖v‖ := by
  have hs (w : V) : Real.sqrt (GradientForm.energy vol (d w)) ≤ Real.sqrt C * ‖w‖ := by
    have h := Real.sqrt_le_sqrt (hE w)
    simpa only [Real.sqrt_mul hC, Real.sqrt_sq_eq_abs, abs_norm] using h
  calc
    _ ≤ Real.sqrt (GradientForm.energy vol (d u)) * Real.sqrt (GradientForm.energy vol (d v)) :=
      integralForm_cauchy vol d hd u v
    _ ≤ (Real.sqrt C * ‖u‖) * (Real.sqrt C * ‖v‖) :=
      mul_le_mul (hs u) (hs v) (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    _ = (Real.sqrt C) ^ 2 * ‖u‖ * ‖v‖ := by ring
    _ = _ := by rw [Real.sq_sqrt hC]

def boundedIntegralForm (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ))
    (hd : ∀ u, MemLp (d u) 2 vol) (C : ℝ) (hC : 0 ≤ C)
    (hE : ∀ u, GradientForm.energy vol (d u) ≤ C * ‖u‖ ^ 2) : V →L[ℝ] V →L[ℝ] ℝ :=
  (integralForm vol d hd).mkContinuous₂ C (fun u v => by
    simpa only [Real.norm_eq_abs] using integralForm_bound vol d hd C hC hE u v)

variable (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ)) (hd : ∀ u, MemLp (d u) 2 vol)
  (mu : X → ℂ) (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
  (hmu : AEStronglyMeasurable mu vol) (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k)
  (hE : ∀ u, GradientForm.energy vol (d u) = ‖u‖ ^ 2)

def fullForm : V →L[ℝ] V →L[ℝ] ℝ :=
  boundedIntegralForm vol (deformedGradient d mu) (deformed_memLp d hd mu k hk hk1 hmu hm)
    ((1 + k) / (1 - k)) (div_nonneg (by linarith) (by linarith)) (fun u => by
      rw [deformed_energy d mu k hk1 hm u]
      simpa only [hE u] using (NonlinearEnergy.energy_bounds hk hk1 hmu hm (hd u)).2)

theorem fullForm_diag (u : V) :
    fullForm vol d hd mu k hk hk1 hmu hm hE u u = NonlinearEnergy.energy vol mu (d u) := by
  change integralForm vol (deformedGradient d mu) _ u u = _
  rw [integralForm_diag, deformed_energy d mu k hk1 hm u]

theorem fullForm_norm_le : ‖fullForm vol d hd mu k hk hk1 hmu hm hE‖ ≤ (1 + k) / (1 - k) := by
  unfold fullForm boundedIntegralForm
  exact LinearMap.mkContinuous₂_norm_le _ (div_nonneg (by linarith) (by linarith)) _

theorem fullForm_symm (u v : V) :
    fullForm vol d hd mu k hk hk1 hmu hm hE u v = fullForm vol d hd mu k hk hk1 hmu hm hE v u := by
  exact integralForm_symm vol (deformedGradient d mu) _ u v

end Bolza.NonlinearForm

namespace Bolza.NonlinearForm
open Complex MeasureTheory
open scoped ENNReal InnerProductSpace
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [CompleteSpace V]
variable (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ)) (hd : ∀ u, MemLp (d u) 2 vol)
  (mu : X → ℂ) (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
  (hmu : AEStronglyMeasurable mu vol) (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k)
  (hE : ∀ u, GradientForm.energy vol (d u) = ‖u‖ ^ 2)

theorem fullForm_coercive (u : V) :
    ((1 - k) / (1 + k)) * ‖u‖ * ‖u‖ ≤ fullForm vol d hd mu k hk hk1 hmu hm hE u u := by
  rw [fullForm_diag]
  simpa only [hE u, pow_two, mul_assoc] using (NonlinearEnergy.energy_bounds hk hk1 hmu hm (hd u)).1

/-- Full nonlinear weak form, not reference plus its first variation. The
remaining adapter identifies the chosen complete Hilbert norm with D0. -/
def coerciveForm : CoerciveForm V where
  form := fullForm vol d hd mu k hk hk1 hmu hm hE
  c := (1 - k) / (1 + k)
  c_pos := div_pos (by linarith) (by linarith)
  coercive := fullForm_coercive vol d hd mu k hk hk1 hmu hm hE

theorem inverse_bound :
    ‖(coerciveForm vol d hd mu k hk hk1 hmu hm hE).inverse‖ ≤ 1 / ((1 - k) / (1 + k)) :=
  CoerciveForm.norm_inverse_le _

theorem existsUnique_weak (ell : StrongDual ℝ V) : ∃! u : V,
    ∀ v, fullForm vol d hd mu k hk hk1 hmu hm hE u v = ell v :=
  CoerciveForm.existsUnique_weak (coerciveForm vol d hd mu k hk hk1 hmu hm hE) ell

theorem residual_error (ell : StrongDual ℝ V) (trial : V) :
    ‖(coerciveForm vol d hd mu k hk hk1 hmu hm hE).solve ell - trial‖ ≤
      ‖ell - fullForm vol d hd mu k hk hk1 hmu hm hE trial‖ / ((1 - k) / (1 + k)) :=
  CoerciveForm.residual_error_le (coerciveForm vol d hd mu k hk hk1 hmu hm hE) ell trial

end Bolza.NonlinearForm

namespace Bolza.NonlinearForm
open Complex MeasureTheory
open scoped ENNReal InnerProductSpace

/-- k=3/4 lies beyond the linearized k<1/2 gate. This model uses the full
deformed density and the actual normalized real gradient. -/
def threeQuarterForm : CoerciveForm ℝ :=
  coerciveForm (Measure.dirac (0 : ℝ)) (GradientForm.normalizedGradient GradientForm.realDirection 0)
    GradientForm.scalar_gradient_memLp (fun _ => (3 / 4 : ℂ)) (3 / 4) (by norm_num) (by norm_num)
    aestronglyMeasurable_const (Filter.Eventually.of_forall (fun _ => by norm_num [norm_div]))
    (fun u => by rw [GradientForm.scalar_energy, Real.norm_eq_abs, sq_abs])

theorem threeQuarter_unit : threeQuarterForm.form 1 1 = 1 / 7 := by
  have hd : NonlinearEnergy.density (3 / 4 : ℂ) (1 / 2) = 1 / 7 := by
    unfold NonlinearEnergy.density
    rw [NonlinearEnergy.norm_square]
    norm_num [norm_div, Complex.mul_re, Complex.mul_im]
  unfold threeQuarterForm coerciveForm
  dsimp only
  rw [fullForm_diag]
  simp [NonlinearEnergy.energy, GradientForm.normalizedGradient, GradientForm.realDirection]
  simpa only [one_div] using hd

theorem threeQuarter_apply (u v : ℝ) : threeQuarterForm.form u v = u * v / 7 := by
  calc
    _ = threeQuarterForm.form (u • (1 : ℝ)) (v • (1 : ℝ)) := by simp
    _ = u * v * threeQuarterForm.form 1 1 := by
      rw [map_smul, map_smul, smul_apply]
      simp only [smul_eq_mul]
      ring
    _ = _ := by rw [threeQuarter_unit]; ring

theorem threeQuarter_operator (u : ℝ) : threeQuarterForm.operator u = u / 7 := by
  have h := threeQuarterForm.operator_inner u (1 : ℝ)
  rw [threeQuarter_apply] at h
  simp only [Real.inner_apply, mul_one] at h
  exact h

theorem threeQuarter_inverse (u : ℝ) : threeQuarterForm.inverse u = 7 * u := by
  have h := threeQuarterForm.operator_inverse u
  rw [threeQuarter_operator] at h
  linarith

theorem threeQuarter_residual_sharp :
    ‖threeQuarterForm.solve ((InnerProductSpace.toDual ℝ ℝ) 1) - 0‖ =
      ‖(InnerProductSpace.toDual ℝ ℝ) 1 - threeQuarterForm.form 0‖ / threeQuarterForm.c := by
  change ‖threeQuarterForm.inverse ((InnerProductSpace.toDual ℝ ℝ).symm
      ((InnerProductSpace.toDual ℝ ℝ) 1)) - 0‖ =
    ‖(InnerProductSpace.toDual ℝ ℝ) 1 - threeQuarterForm.form 0‖ /
      ((1 - 3 / 4 : ℝ) / (1 + 3 / 4))
  simp only [LinearIsometryEquiv.symm_apply_apply, map_zero, sub_zero,
    threeQuarter_inverse, LinearIsometryEquiv.norm_map]
  norm_num

end Bolza.NonlinearForm
