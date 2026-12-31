/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.EquivariantRegularity

@[expose] public section
noncomputable section
namespace Bolza.EquivariantDifferential
open Complex Topology MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open GluedCurve
local notation "Ic" => 𝓘(ℝ, ℂ)
local notation "R" => 𝓘(ℝ, ℝ)

variable {J : Type*} (s : Finset J) (a b : J → ℕ) (c d : J → Fin 2) (n : Fin 3)

/-- The literal actual scalar component, linear in its specified finite coefficients. -/
def values : (J → ℝ) →ₗ[ℝ] (Space → ℝ) where
  toFun coef p := EquivariantTrial.trial s coef a b c d p n
  map_add' u v := by
    ext p
    simp only [EquivariantTrial.trial, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r u := by
    ext p
    simp only [EquivariantTrial.trial, Pi.smul_apply, smul_eq_mul, mul_assoc,
      Finset.mul_sum, RingHom.id_apply]

theorem smooth_values (coef : J → ℝ) : ContMDiff Ic R ω (values s a b c d n coef) :=
  EquivariantRegularity.trial_analytic s coef a b c d n

/-- Actual manifold differential; no surface strong-Laplacian domain is asserted. -/
def differential (coef : J → ℝ) (p : Space) : TangentSpace Ic p →L[ℝ] ℝ :=
  mfderiv Ic R (values s a b c d n coef) p

theorem has_differential (coef : J → ℝ) (p : Space) :
    HasMFDerivAt Ic R (values s a b c d n coef) p (differential s a b c d n coef p) :=
  (((smooth_values s a b c d n coef).mdifferentiable (by simp)) p).hasMFDerivAt

theorem tangent_continuous (coef : J → ℝ) :
    Continuous (tangentMap Ic R (values s a b c d n coef)) :=
  (smooth_values s a b c d n coef).continuous_tangentMap (by simp)

/-- Directional evaluation is derived from the literal trial's actual differential. -/
def directional (Y : ∀ p : Space, TangentSpace Ic p) : (J → ℝ) →ₗ[ℝ] (Space → ℝ) where
  toFun coef p := differential s a b c d n coef p (Y p)
  map_add' u v := by
    ext p
    change (mfderiv Ic R (values s a b c d n (u + v)) p) (Y p) = _
    rw [map_add, mfderiv_add
      (((smooth_values s a b c d n u).mdifferentiable (by simp)) p)
      (((smooth_values s a b c d n v).mdifferentiable (by simp)) p)]
    rfl
  map_smul' r u := by
    ext p
    change (mfderiv Ic R (values s a b c d n (r • u)) p) (Y p) = _
    rw [map_smul, const_smul_mfderiv
      (((smooth_values s a b c d n u).mdifferentiable (by simp)) p) r]
    rfl

theorem directional_continuous (Y : ∀ p : Space, TangentSpace Ic p)
    (hY : Continuous (fun p : Space => (⟨p, Y p⟩ : TangentBundle Ic Space))) (coef : J → ℝ) :
    Continuous (directional s a b c d n Y coef) := by
  have h := (tangentBundleModelSpaceHomeomorph R).continuous_toFun.comp
    ((tangent_continuous s a b c d n coef).comp hY)
  exact continuous_snd.comp h

variable (vol : Measure Space) [IsFiniteMeasure vol]

theorem directional_memLp (Y : ∀ p : Space, TangentSpace Ic p)
    (hY : Continuous (fun p : Space => (⟨p, Y p⟩ : TangentBundle Ic Space)))
    (coef : J → ℝ) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    MemLp (directional s a b c d n Y coef) r vol :=
  ContinuousMap.memLp (p := r) (μ := vol) ℝ
    ⟨_, directional_continuous s a b c d n Y hY coef⟩

/-- Two actual directional derivatives give the existing normalized complex
coefficient; identifying the fields as physical orthonormal frames is separate. -/
def complexDifferential (Y Z : ∀ p : Space, TangentSpace Ic p) :
    (J → ℝ) →ₗ[ℝ] (Space → ℂ) :=
  GradientForm.normalizedGradient (directional s a b c d n Y) (directional s a b c d n Z)

theorem complexDifferential_memLp (Y Z : ∀ p : Space, TangentSpace Ic p)
    (hY : Continuous (fun p : Space => (⟨p, Y p⟩ : TangentBundle Ic Space)))
    (hZ : Continuous (fun p : Space => (⟨p, Z p⟩ : TangentBundle Ic Space))) (coef : J → ℝ) :
    MemLp (complexDifferential s a b c d n Y Z coef) 2 vol := by
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact GradientForm.normalizedGradient_memLp vol _ _
    (fun u => directional_memLp s a b c d n vol Y hY u 2)
    (fun u => directional_memLp s a b c d n vol Z hZ u 2) coef

/-- Exact energy identity in the two specified directions, without claiming a
physical reference metric or a global continuous orthonormal frame. -/
theorem coefficient_energy (Y Z : ∀ p : Space, TangentSpace Ic p) (coef : J → ℝ) :
    GradientForm.energy vol (complexDifferential s a b c d n Y Z coef) =
      ∫ p, (directional s a b c d n Y coef p) ^ 2 +
        (directional s a b c d n Z coef p) ^ 2 ∂vol :=
  GradientForm.energy_normalizedGradient vol _ _ coef

/-- Actual finite-volume L2 square loads for any finite choice of literal
components and coefficients, including all three cyclic components together. -/
theorem square_load_memLp {K : Type*} (t : Finset K) (idx : K → Fin 3) (coef : K → J → ℝ) :
    MemLp (fun p => ∑ i ∈ t, (values s a b c d (idx i) (coef i) p) ^ 2) 2 vol := by
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact KernelLoads.squares_memLp vol _
    (fun i => EquivariantTrial.values_memLp s (coef i) a b c d (idx i) vol 4) t

end Bolza.EquivariantDifferential
