/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.AtlasTrial
public import Bolza.GradientForm
public import Bolza.KernelLoads
public import Bolza.SchurMass
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

@[expose] public section
noncomputable section
namespace Bolza.TrialDifferential
open Complex Topology MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open GluedCurve CurveAtlas

/-- The canonical Borel structure on the constructed analytic curve. -/
instance borelStructure : MeasurableSpace Space := borel Space
instance borelSpace : BorelSpace Space := ⟨rfl⟩

local notation "I" => 𝓘(ℝ, ℂ)
local notation "R" => 𝓘(ℝ, ℝ)

variable {J : Type*} (s : Finset J) (a b : J → ℕ) (c : J → Fin 2)

/-- The actual finite invariant family, linear in its real coefficients. -/
def values : (J → ℝ) →ₗ[ℝ] (Space → ℝ) where
  toFun coef := GlobalTrial.trial s coef a b c
  map_add' u v := by
    ext p
    obtain ⟨i, q, rfl⟩ := inclusion_cover p
    simp only [GlobalTrial.restriction, Pi.add_apply, BranchChart.affineTrial, add_mul,
      Finset.sum_add_distrib]
  map_smul' r u := by
    ext p
    obtain ⟨i, q, rfl⟩ := inclusion_cover p
    simp only [GlobalTrial.restriction, Pi.smul_apply, smul_eq_mul, BranchChart.affineTrial,
      mul_assoc, Finset.mul_sum, RingHom.id_apply]

theorem smooth_values (coef : J → ℝ) : ContMDiff I R ω (values s a b c coef) :=
  AtlasTrial.global_analytic s coef a b c

/-- The differential is the manifold derivative on the actual constructed atlas. -/
def differential (coef : J → ℝ) (p : Space) : TangentSpace I p →L[ℝ] ℝ :=
  mfderiv I R (values s a b c coef) p

theorem has_differential (coef : J → ℝ) (p : Space) :
    HasMFDerivAt I R (values s a b c coef) p (differential s a b c coef p) :=
  (((smooth_values s a b c coef).mdifferentiable (by simp)) p).hasMFDerivAt

theorem differential_constant (coef : J → ℝ) (t : ℝ)
    (hconst : ∀ p, values s a b c coef p = t) (p : Space) :
    differential s a b c coef p = 0 := by
  change mfderiv I R (values s a b c coef) p = _
  rw [show values s a b c coef = (fun _ : Space => t) from funext hconst]
  exact mfderiv_const

theorem tangent_continuous (coef : J → ℝ) :
    Continuous (tangentMap I R (values s a b c coef)) :=
  (smooth_values s a b c coef).continuous_tangentMap (by simp)

/-- Continuous tangent fields are inputs here, not asserted orthonormal frames. -/
def directional (Y : ∀ p : Space, TangentSpace I p) :
    (J → ℝ) →ₗ[ℝ] (Space → ℝ) where
  toFun coef p := differential s a b c coef p (Y p)
  map_add' u v := by
    ext p
    change (mfderiv I R (values s a b c (u + v)) p) (Y p) = _
    rw [map_add, mfderiv_add
      (((smooth_values s a b c u).mdifferentiable (by simp)) p)
      (((smooth_values s a b c v).mdifferentiable (by simp)) p)]
    rfl
  map_smul' r u := by
    ext p
    change (mfderiv I R (values s a b c (r • u)) p) (Y p) = _
    rw [map_smul, const_smul_mfderiv
      (((smooth_values s a b c u).mdifferentiable (by simp)) p) r]
    rfl

theorem directional_continuous (Y : ∀ p : Space, TangentSpace I p)
    (hY : Continuous (fun p : Space => (⟨p, Y p⟩ : TangentBundle I Space))) (coef : J → ℝ) :
    Continuous (directional s a b c Y coef) := by
  have h := (tangentBundleModelSpaceHomeomorph R).continuous_toFun.comp
    ((tangent_continuous s a b c coef).comp hY)
  exact continuous_snd.comp h

variable (vol : Measure Space) [IsFiniteMeasure vol]

theorem values_memLp (coef : J → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    MemLp (values s a b c coef) p vol :=
  ContinuousMap.memLp (p := p) (μ := vol) ℝ (GlobalTrial.trial s coef a b c)

theorem directional_memLp (Y : ∀ p : Space, TangentSpace I p)
    (hY : Continuous (fun p : Space => (⟨p, Y p⟩ : TangentBundle I Space)))
    (coef : J → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    MemLp (directional s a b c Y coef) p vol :=
  ContinuousMap.memLp (p := p) (μ := vol) ℝ
    ⟨directional s a b c Y coef, directional_continuous s a b c Y hY coef⟩

/-- Actual differential components give an L2 complex coefficient. Identifying
Y,Z as orthonormal directions and vol as geometric area is a separate adapter. -/
def complexDifferential (Y Z : ∀ p : Space, TangentSpace I p) :
    (J → ℝ) →ₗ[ℝ] (Space → ℂ) :=
  GradientForm.normalizedGradient (directional s a b c Y) (directional s a b c Z)

theorem complexDifferential_memLp (Y Z : ∀ p : Space, TangentSpace I p)
    (hY : Continuous (fun p : Space => (⟨p, Y p⟩ : TangentBundle I Space)))
    (hZ : Continuous (fun p : Space => (⟨p, Z p⟩ : TangentBundle I Space))) (coef : J → ℝ) :
    MemLp (complexDifferential s a b c Y Z coef) 2 vol := by
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact GradientForm.normalizedGradient_memLp vol _ _
    (fun u => directional_memLp s a b c vol Y hY u 2)
    (fun u => directional_memLp s a b c vol Z hZ u 2) coef

theorem complexDifferential_constant (Y Z : ∀ p : Space, TangentSpace I p)
    (coef : J → ℝ) (t : ℝ) (hconst : ∀ p, values s a b c coef p = t) :
    complexDifferential s a b c Y Z coef = 0 := by
  funext p
  change (1 / 2 : ℂ) * ((differential s a b c coef p (Y p) : ℝ) -
    Complex.I * (differential s a b c coef p (Z p) : ℝ)) = 0
  rw [differential_constant s a b c coef t hconst p]
  simp

theorem coefficient_energy (Y Z : ∀ p : Space, TangentSpace I p) (coef : J → ℝ) :
    GradientForm.energy vol (complexDifferential s a b c Y Z coef) =
      ∫ p, (directional s a b c Y coef p) ^ 2 + (directional s a b c Z coef p) ^ 2 ∂vol :=
  GradientForm.energy_normalizedGradient vol _ _ coef

theorem variation_integrable (Y Z : ∀ p : Space, TangentSpace I p)
    (hY : Continuous (fun p : Space => (⟨p, Y p⟩ : TangentBundle I Space)))
    (hZ : Continuous (fun p : Space => (⟨p, Z p⟩ : TangentBundle I Space)))
    (mu : Space → ℂ) (k : ℝ) (hmu : AEStronglyMeasurable mu vol)
    (hm : ∀ᵐ p ∂vol, ‖mu p‖ ≤ k) (u v : J → ℝ) :
    Integrable (fun p => (mu p * complexDifferential s a b c Y Z u p *
      complexDifferential s a b c Y Z v p).re) vol :=
  GradientForm.variation_integrable hmu hm
    (complexDifferential_memLp s a b c vol Y Z hY hZ u)
    (complexDifferential_memLp s a b c vol Y Z hY hZ v)

/-- Actual L4 regularity supplies the square-load requirement of the shifted kernel. -/
theorem square_load_memLp {K : Type*} (t : Finset K) (coef : K → J → ℝ) :
    MemLp (fun p => ∑ i ∈ t, (values s a b c (coef i) p) ^ 2) 2 vol := by
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact KernelLoads.squares_memLp vol _ (fun i => values_memLp s a b c vol (coef i) 4) t

theorem weighted_load_memLp {K : Type*} (t : Finset K) (coef : K → J → ℝ)
    (mu : Space → ℂ) (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
    (hmu : AEStronglyMeasurable mu vol) (hm : ∀ᵐ p ∂vol, ‖mu p‖ ≤ k) :
    MemLp (fun p => KernelForm.weight mu p * ∑ i ∈ t, (values s a b c (coef i) p) ^ 2) 2 vol :=
  KernelLoads.weighted_memLp vol mu k hk hk1 hmu hm _ (square_load_memLp s a b c vol t coef)

theorem values_L2 (coef : J → ℝ) : MemLp (values s a b c coef) 2 vol := by
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact values_memLp s a b c vol coef 2

def massForm : (J → ℝ) →ₗ[ℝ] (J → ℝ) →ₗ[ℝ] ℝ :=
  MassWeak.mass vol (values s a b c) (values_L2 s a b c vol)

theorem mass_one (one : J → ℝ) (hone : ∀ p, values s a b c one p = 1) (u : J → ℝ) :
    massForm s a b c vol one u = ∫ p, values s a b c u p ∂vol := by
  rw [massForm, MassWeak.mass_apply]
  simp only [hone, one_mul]

theorem mass_total (one : J → ℝ) (hone : ∀ p, values s a b c one p = 1) :
    massForm s a b c vol one one = vol.real Set.univ := by
  rw [mass_one s a b c vol one hone]
  simp only [hone, integral_const, smul_eq_mul, mul_one]

theorem centered_mean_zero (one : J → ℝ) (hone : ∀ p, values s a b c one p = 1)
    (hT : vol.real Set.univ ≠ 0) (u : J → ℝ) :
    (∫ p, values s a b c (SchurMass.center (massForm s a b c vol) one u) p ∂vol) = 0 := by
  rw [← mass_one s a b c vol one hone]
  exact SchurMass.centered_orthogonal _ one
    (by rw [mass_total s a b c vol one hone]; exact hT) u

def referenceForm (Y Z : ∀ p : Space, TangentSpace I p)
    (hY : Continuous (fun p : Space => (⟨p, Y p⟩ : TangentBundle I Space)))
    (hZ : Continuous (fun p : Space => (⟨p, Z p⟩ : TangentBundle I Space))) :
    (J → ℝ) →ₗ[ℝ] (J → ℝ) →ₗ[ℝ] ℝ :=
  NonlinearForm.integralForm vol (complexDifferential s a b c Y Z)
    (complexDifferential_memLp s a b c vol Y Z hY hZ)

theorem reference_constant (Y Z : ∀ p : Space, TangentSpace I p)
    (hY : Continuous (fun p : Space => (⟨p, Y p⟩ : TangentBundle I Space)))
    (hZ : Continuous (fun p : Space => (⟨p, Z p⟩ : TangentBundle I Space)))
    (one : J → ℝ) (hone : ∀ p, values s a b c one p = 1) (u : J → ℝ) :
    referenceForm s a b c vol Y Z hY hZ one u = 0 := by
  rw [referenceForm, NonlinearForm.integralForm_apply,
    complexDifferential_constant s a b c Y Z one 1 hone]
  simp

/-- The constant-kernel input of Schur energy transfer is derived from actual
derivatives; it is not supplied as a separate energy-kernel assumption. -/
theorem energy_center (Y Z : ∀ p : Space, TangentSpace I p)
    (hY : Continuous (fun p : Space => (⟨p, Y p⟩ : TangentBundle I Space)))
    (hZ : Continuous (fun p : Space => (⟨p, Z p⟩ : TangentBundle I Space)))
    (one : J → ℝ) (hone : ∀ p, values s a b c one p = 1) (u : J → ℝ) :
    let q := referenceForm s a b c vol Y Z hY hZ
    q (SchurMass.center (massForm s a b c vol) one u)
      (SchurMass.center (massForm s a b c vol) one u) = q u u := by
  exact SchurMass.energy_center _ _ one
    (NonlinearForm.integralForm_symm vol _ _) (reference_constant s a b c vol Y Z hY hZ one hone) u

/-- The actual {1,beta} invariant family contains a genuine constant element. -/
theorem one_coefficients (p : Space) :
    values Finset.univ (fun _ : Fin 2 => 0) (fun _ => 0) (fun j => j) ![1, 0] p = 1 := by
  obtain ⟨i, q, rfl⟩ := inclusion_cover p
  change GlobalTrial.trial _ _ _ _ _ (inclusion i q) = 1
  rw [GlobalTrial.restriction]
  norm_num [BranchChart.affineTrial, Fin.sum_univ_two]

/-- Nonconstant actual curve function; this finite Borel measure is a model,
not the intended geometric volume. The general theorem above applies to every
finite Borel volume once the physical volume adapter has been supplied. -/
theorem value_model :
    let f := GlobalTrial.trial Finset.univ (fun _ : Fin 2 => 1)
      (fun _ => 0) (fun _ => 0) (fun j => j)
    MemLp f 4 (Measure.dirac infinity) ∧ f infinity = 1 ∧
      ∃ p : Affine, p.val.1 = 4 ∧ f (inclusion false p) = 409 / 289 := by
  dsimp
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact ⟨values_memLp Finset.univ (fun _ : Fin 2 => 0) (fun _ => 0) (fun j => j)
    (Measure.dirac infinity) (fun _ => 1) 4, GlobalTrial.model⟩

/-- A two-point measure exercises the actual nonconstant curve function at both
supports, rather than testing only a constant mode almost everywhere. -/
theorem two_point_model :
    let f := GlobalTrial.trial Finset.univ (fun _ : Fin 2 => 1)
      (fun _ => 0) (fun _ => 0) (fun j => j);
    ∃ p : Affine, p.val.1 = 4 ∧
      MemLp f 4 (Measure.dirac infinity + Measure.dirac (inclusion false p)) ∧
      (∫ q, (f q) ^ 2 ∂(Measure.dirac infinity + Measure.dirac (inclusion false p))) =
        1 + (409 / 289 : ℝ) ^ 2 := by
  dsimp
  obtain ⟨hi, p, hx, hp⟩ := GlobalTrial.model
  refine ⟨p, hx, ?_, ?_⟩
  · letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
    exact values_memLp Finset.univ (fun _ : Fin 2 => 0) (fun _ => 0) (fun j => j)
      (Measure.dirac infinity + Measure.dirac (inclusion false p)) (fun _ => 1) 4
  · rw [integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top)]
    simp only [integral_dirac, hi, hp, one_pow]

end Bolza.TrialDifferential
