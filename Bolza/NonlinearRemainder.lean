/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NonlinearForm
public import Bolza.TraceTransfer
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

@[expose] public section
noncomputable section
namespace Bolza.NonlinearRemainder
open Complex MeasureTheory
open scoped ENNReal InnerProductSpace

def constant (k : ℝ) : ℝ := 2 * k ^ 2 / (1 - k)

theorem constant_nonneg (k : ℝ) (hk1 : k < 1) : 0 ≤ constant k :=
  div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sub_nonneg.mpr hk1.le)

variable {X V : Type*} [MeasurableSpace X] [AddCommGroup V] [Module ℝ V]
variable (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ)) (hd : ∀ u, MemLp (d u) 2 vol)
  (mu : X → ℂ) (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
  (hmu : AEStronglyMeasurable mu vol) (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k)

/-- Algebraic test-space remainder. No function-L² norm is equated to the
Dirichlet norm here; this form can therefore be used directly in B's domain. -/
def form : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  NonlinearForm.integralForm vol (NonlinearForm.deformedGradient d mu)
      (NonlinearForm.deformed_memLp d hd mu k hk hk1 hmu hm) -
    NonlinearForm.integralForm vol d hd - GradientForm.l2Form vol d hd mu k hmu hm

theorem form_diag (u : V) :
    form vol d hd mu k hk hk1 hmu hm u u = NonlinearEnergy.remainder vol mu (d u) := by
  change NonlinearForm.integralForm vol (NonlinearForm.deformedGradient d mu) _ u u -
    NonlinearForm.integralForm vol d hd u u - FormPullback.variation vol mu (d u) (d u) = _
  rw [NonlinearForm.integralForm_diag, NonlinearForm.deformed_energy d mu k hk1 hm,
    NonlinearForm.integralForm_diag]
  have h := NonlinearEnergy.energy_decomposition hk hk1 hmu hm (hd u)
  linarith

theorem form_symm (u v : V) :
    form vol d hd mu k hk hk1 hmu hm u v = form vol d hd mu k hk hk1 hmu hm v u := by
  change NonlinearForm.integralForm vol (NonlinearForm.deformedGradient d mu) _ u v -
      NonlinearForm.integralForm vol d hd u v - FormPullback.variation vol mu (d u) (d v) =
    NonlinearForm.integralForm vol (NonlinearForm.deformedGradient d mu) _ v u -
      NonlinearForm.integralForm vol d hd v u - FormPullback.variation vol mu (d v) (d u)
  rw [NonlinearForm.integralForm_symm vol (NonlinearForm.deformedGradient d mu) _ u v,
    NonlinearForm.integralForm_symm vol d hd u v, FormPullback.variation_symm vol mu (d u) (d v)]

theorem form_nonneg (u : V) : 0 ≤ form vol d hd mu k hk hk1 hmu hm u u := by
  rw [form_diag]
  exact (NonlinearEnergy.remainder_bound hk hk1 hmu hm (hd u)).1

theorem form_diag_le (u : V) :
    form vol d hd mu k hk hk1 hmu hm u u ≤ constant k * GradientForm.energy vol (d u) := by
  rw [form_diag]
  exact (NonlinearEnergy.remainder_bound hk hk1 hmu hm (hd u)).2

/-- Reuse Mathlib's semidefinite Cauchy–Schwarz, including degenerate R₂. -/
theorem form_cauchy_sq (u v : V) :
    (form vol d hd mu k hk hk1 hmu hm u v) ^ 2 ≤
      form vol d hd mu k hk hk1 hmu hm u u * form vol d hd mu k hk hk1 hmu hm v v :=
  LinearMap.BilinForm.apply_sq_le_of_symm _ (form_nonneg vol d hd mu k hk hk1 hmu hm)
    ⟨form_symm vol d hd mu k hk hk1 hmu hm⟩ u v

theorem form_domination (u v : V) :
    |form vol d hd mu k hk hk1 hmu hm u v| ≤
      constant k * Real.sqrt (GradientForm.energy vol (d u)) *
        Real.sqrt (GradientForm.energy vol (d v)) := by
  have hC := constant_nonneg k hk1
  have hu := form_nonneg vol d hd mu k hk hk1 hmu hm u
  have hv := form_nonneg vol d hd mu k hk hk1 hmu hm v
  calc
    _ ≤ Real.sqrt (form vol d hd mu k hk hk1 hmu hm u u) *
        Real.sqrt (form vol d hd mu k hk hk1 hmu hm v v) := by
      simpa only [Real.sqrt_mul hu] using Real.abs_le_sqrt (form_cauchy_sq vol d hd mu k hk hk1 hmu hm u v)
    _ ≤ Real.sqrt (constant k * GradientForm.energy vol (d u)) *
        Real.sqrt (constant k * GradientForm.energy vol (d v)) :=
      mul_le_mul (Real.sqrt_le_sqrt (form_diag_le vol d hd mu k hk hk1 hmu hm u))
        (Real.sqrt_le_sqrt (form_diag_le vol d hd mu k hk hk1 hmu hm v))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul hC, Real.sqrt_mul hC]
      calc
        _ = (Real.sqrt (constant k)) ^ 2 * Real.sqrt (GradientForm.energy vol (d u)) *
            Real.sqrt (GradientForm.energy vol (d v)) := by ring
        _ = _ := by rw [Real.sq_sqrt hC]

theorem form_transfer (u v u' v' : V) (Eu Ev : ℝ)
    (hEu : GradientForm.energy vol (d (u' - u)) ≤ Eu)
    (hEv : GradientForm.energy vol (d (v' - v)) ≤ Ev) :
    |form vol d hd mu k hk hk1 hmu hm u' v' - form vol d hd mu k hk hk1 hmu hm u v| ≤
      constant k * (Real.sqrt Eu * Real.sqrt (GradientForm.energy vol (d v)) +
        Real.sqrt (GradientForm.energy vol (d u)) * Real.sqrt Ev + Real.sqrt Eu * Real.sqrt Ev) := by
  have hb (x y : V) : |form vol d hd mu k hk hk1 hmu hm x y| ≤ constant k *
      Real.sqrt (NonlinearForm.integralForm vol d hd x x) *
        Real.sqrt (NonlinearForm.integralForm vol d hd y y) := by
    rw [NonlinearForm.integralForm_diag, NonlinearForm.integralForm_diag]
    exact form_domination vol d hd mu k hk hk1 hmu hm x y
  have h := BilinearTransfer.transfer_of_energy_le (NonlinearForm.integralForm vol d hd)
    (form vol d hd mu k hk hk1 hmu hm) (constant k) (constant_nonneg k hk1) hb u v u' v' Eu Ev
    (by simpa only [NonlinearForm.integralForm_diag] using hEu)
    (by simpa only [NonlinearForm.integralForm_diag] using hEv)
  simpa only [NonlinearForm.integralForm_diag] using h

end Bolza.NonlinearRemainder

namespace Bolza.FormTransfer
open MeasureTheory
open scoped InnerProductSpace
variable {X U H n : Type*} [MeasurableSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [Fintype n] [DecidableEq n]
  (b : OrthonormalBasis n ℝ U) (V E : Submodule ℝ H) [E.HasOrthogonalProjection]
  (Q : U →ₗᵢ[ℝ] H) (hQ : ∀ x, Q x ∈ V)
  (hpres : ∀ v : V, E.starProjection (v : H) ∈ V)
  (q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Λ : ℝ)
  (hsym : ∀ u v, q u v = q v u)
  (heigen : ∀ (e v : V), (e : H) ∈ E → q e v = Λ * ⟪e, v⟫_ℝ)
  (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ)) (hd : ∀ u, MemLp (d u) 2 vol)
  (hD : ∀ u, q u u = GradientForm.energy vol (d u))
  (mu : X → ℂ) (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
  (hmu : AEStronglyMeasurable mu vol) (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k)

include hsym heigen hD in
/-- The actual R₂ form feeds the already constructed polar transfer. The
ambient L² norm and Dirichlet energy remain distinct in this statement. -/
theorem polar_remainder_transfer (γ : ℝ) (hγ : 0 < γ) (hΛ : 0 ≤ Λ)
    (hgap : ∀ w : V, (w : H) ∈ Eᗮ → (Λ + γ) * ‖w‖ ^ 2 ≤ q w w)
    (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε < 1) (hleak : ‖Gram.leakageOperator E Q‖ ≤ ε) (x y : U) :
    |NonlinearRemainder.form vol d hd mu k hk hk1 hmu hm
        (normalizedTrial b V E Q hQ hpres x) (normalizedTrial b V E Q hQ hpres y) -
      NonlinearRemainder.form vol d hd mu k hk hk1 hmu hm (trial V Q hQ x) (trial V Q hQ y)| ≤
      NonlinearRemainder.constant k *
        (Real.sqrt (polarEnergyBudget V Q hQ q Λ γ ε x) *
            Real.sqrt (q (trial V Q hQ y) (trial V Q hQ y)) +
          Real.sqrt (q (trial V Q hQ x) (trial V Q hQ x)) *
            Real.sqrt (polarEnergyBudget V Q hQ q Λ γ ε y) +
          Real.sqrt (polarEnergyBudget V Q hQ q Λ γ ε x) *
            Real.sqrt (polarEnergyBudget V Q hQ q Λ γ ε y)) := by
  apply polar_bilinear_transfer b V E Q hQ hpres q Λ hsym heigen γ hγ hΛ hgap
    ε hε hε1 hleak _ _ (NonlinearRemainder.constant_nonneg k hk1)
  intro u v
  rw [hD u, hD v]
  exact NonlinearRemainder.form_domination vol d hd mu k hk hk1 hmu hm u v

include hsym heigen hD in
theorem polar_remainder_trace (γ : ℝ) (hγ : 0 < γ) (hΛ : 0 ≤ Λ)
    (hgap : ∀ w : V, (w : H) ∈ Eᗮ → (Λ + γ) * ‖w‖ ^ 2 ≤ q w w)
    (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε < 1) (hleak : ‖Gram.leakageOperator E Q‖ ≤ ε) :
    |(TestForms.matrix b (normalizedTrialLinearMap b V E Q hQ hpres)
        (NonlinearRemainder.form vol d hd mu k hk hk1 hmu hm)).trace -
      (TestForms.matrix b (trialLinearMap V Q hQ)
        (NonlinearRemainder.form vol d hd mu k hk hk1 hmu hm)).trace| ≤
      traceBudget b V Q hQ q Λ γ ε (NonlinearRemainder.constant k) := by
  apply polar_trace_transfer b V E Q hQ hpres q Λ hsym heigen γ hγ hΛ hgap
    ε hε hε1 hleak _ _ (NonlinearRemainder.constant_nonneg k hk1)
  intro u v
  rw [hD u, hD v]
  exact NonlinearRemainder.form_domination vol d hd mu k hk hk1 hmu hm u v

end Bolza.FormTransfer

namespace Bolza.NonlinearRemainder
open Complex MeasureTheory
open scoped ENNReal

def imaginaryGradient : ℝ →ₗ[ℝ] (ℝ → ℂ) :=
  GradientForm.normalizedGradient 0 (-GradientForm.realDirection)

theorem imaginary_memLp (u : ℝ) : MemLp (imaginaryGradient u) 2 (Measure.dirac (0 : ℝ)) := by
  apply GradientForm.normalizedGradient_memLp
  · intro v; exact memLp_const 0
  · intro v
    simpa [GradientForm.realDirection] using
      (memLp_const (μ := Measure.dirac (0 : ℝ)) (p := (2 : ℝ≥0∞)) (-v))

theorem imaginary_energy (u : ℝ) :
    GradientForm.energy (Measure.dirac (0 : ℝ)) (imaginaryGradient u) = u ^ 2 := by
  unfold imaginaryGradient
  rw [GradientForm.energy_normalizedGradient]
  simp [GradientForm.realDirection]

def modelForm : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ :=
  form (Measure.dirac (0 : ℝ)) imaginaryGradient imaginary_memLp (fun _ => (1 / 4 : ℂ))
    (1 / 4) (by norm_num) (by norm_num) aestronglyMeasurable_const GradientForm.quarter_bound

theorem model_unit : modelForm 1 1 = 1 / 6 := by
  change form (Measure.dirac (0 : ℝ)) imaginaryGradient imaginary_memLp _ _ _ _ _ _ 1 1 = _
  rw [form_diag]
  have he : imaginaryGradient 1 = (fun _ => I / 2) := by
    funext x
    simp [imaginaryGradient, GradientForm.normalizedGradient, GradientForm.realDirection]
    <;> ring
  rw [he]
  have hc : NonlinearEnergy.remainder (Measure.dirac (0 : ℝ)) (fun _ => (1 / 4 : ℂ))
      (fun _ => I / 2) = NonlinearEnergy.remainderDensity (1 / 4 : ℂ) (I / 2) := by
    simp [NonlinearEnergy.remainder]
  rw [hc]
  norm_num [NonlinearEnergy.remainderDensity, norm_div, Complex.mul_re, Complex.mul_im]

theorem model_apply (u v : ℝ) : modelForm u v = u * v / 6 := by
  calc
    _ = modelForm (u • (1 : ℝ)) (v • (1 : ℝ)) := by simp
    _ = u * v * modelForm 1 1 := by
      rw [map_smul, map_smul, LinearMap.smul_apply]
      simp only [smul_eq_mul]
      ring
    _ = _ := by rw [model_unit]; ring

theorem model_sharp : |modelForm 1 1| = constant (1 / 4) *
    Real.sqrt (GradientForm.energy (Measure.dirac (0 : ℝ)) (imaginaryGradient 1)) *
      Real.sqrt (GradientForm.energy (Measure.dirac (0 : ℝ)) (imaginaryGradient 1)) := by
  rw [model_unit, imaginary_energy]
  norm_num [constant]

theorem model_transfer (u v u' v' : ℝ) : |modelForm u' v' - modelForm u v| ≤ (1 / 6 : ℝ) *
    (Real.sqrt ((u' - u) ^ 2) * Real.sqrt (v ^ 2) + Real.sqrt (u ^ 2) * Real.sqrt ((v' - v) ^ 2) +
      Real.sqrt ((u' - u) ^ 2) * Real.sqrt ((v' - v) ^ 2)) := by
  have h := form_transfer (Measure.dirac (0 : ℝ)) imaginaryGradient imaginary_memLp
    (fun _ => (1 / 4 : ℂ)) (1 / 4) (by norm_num) (by norm_num) aestronglyMeasurable_const
    GradientForm.quarter_bound u v u' v' ((u' - u) ^ 2) ((v' - v) ^ 2)
    (by rw [imaginary_energy]) (by rw [imaginary_energy])
  norm_num only [constant] at h
  simpa only [modelForm, imaginary_energy] using h

end Bolza.NonlinearRemainder
