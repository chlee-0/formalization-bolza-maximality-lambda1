/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.ThinPartIntrinsicSpectrum
public import Bolza.SchurMass
public import Bolza.TrialWitness

/-! Actual source H1 mass, metric energy and intrinsic spectral comparison.
The variational inequality is derived, not supplied as a correctness premise. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalitySourceRayleigh
open Topology Set Filter MeasureTheory Bundle
open scoped UpperHalfPlane ContDiff Manifold ENNReal InnerProductSpace
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ, Plane)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [RiemannianBundle (fun y : M => TangentSpace P y)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)]
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → M) (e : Ambient Γ ≃ₜ M)
    (ep : ∀ z, e (ambientProjection Γ z) = pr z)
    (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr)
    (hg : ∀ (z : ℍ) (v u : TangentSpace 𝓘(ℝ,ℂ) z),
      @inner ℝ (TangentSpace P (pr z)) _ (mfderiv 𝓘(ℝ,ℂ) P pr z v) (mfderiv 𝓘(ℝ,ℂ) P pr z u) =
        upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z u))
    (A : ThinPartAmbientL2.Cover Γ h)
local notation "ha" => ThinPartIsometryAnalytic.groups_analytic Γ
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e
local notation "ν" => ThinPartAmbientVolume.metricVolume Γ h
local notation "H" => ThinPartSourceH1.ScalarH1 Γ h pr e ep sm hg A
local notation "E" => ThinPartSourceH1.h1Equiv Γ h pr e ep sm hg A
local notation "sv" => ThinPartSourceH1.value Γ h pr e ep sm hg A
local notation "U" => ThinPartSourceVolume.scalarL2Equiv Γ h pr e ep sm hg
local instance : NormedAddCommGroup (ThinPartAmbientScalarH1.ScalarH1 A ha) :=
  ThinPartAmbientScalarH1.scalarNormedGroup A ha
local instance : InnerProductSpace ℝ (ThinPartAmbientScalarH1.ScalarH1 A ha) :=
  ThinPartAmbientScalarH1.scalarInnerProduct A ha
include ep sm hg

/-- Actual H1 inclusion into L2 of the original metric volume. -/
def valueLinear : H →ₗ[ℝ] Lp ℝ 2 μ :=
  (ThinPartSourceH1.valueDomain Γ h pr e ep sm hg A).subtype

/-- The mass is fixed by actual source L2 values; it is not a free form. -/
def massForm : H →ₗ[ℝ] H →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => inner ℝ (valueLinear Γ h pr e ep sm hg A u)
    (valueLinear Γ h pr e ep sm hg A v))
    (by intro u v w; rw [map_add,inner_add_left])
    (by intro r u v; rw [map_smul]; simp [inner_smul_left])
    (by intro u v w; rw [map_add,inner_add_right])
    (by intro r u v; rw [map_smul]; simp [inner_smul_right])

/-- Transport of the actual complete-H1 gradient form; its source integral is proved below. -/
def energyForm : H →ₗ[ℝ] H →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => inner ℝ (E u) (E v) -
    inner ℝ (ThinPartAmbientCentering.valueLinear A ha (E u))
      (ThinPartAmbientCentering.valueLinear A ha (E v)))
    (by intro u v w; simp only [map_add,inner_add_left]; ring)
    (by intro r u v; simp only [map_smul,real_inner_smul_left]; ring)
    (by intro u v w; simp only [map_add,inner_add_right]; ring)
    (by intro r u v; simp only [map_smul,real_inner_smul_right]; ring)

/-- Constant admission comes from the proved Stokes/complete-H1 construction. -/
def one : H := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI : IsFiniteMeasure ν := ThinPartUniformizingAction.finite_volume Γ h ha
  exact (E).symm (ThinPartAmbientCentering.constant A ha 1)

theorem mass_diag (u : H) : massForm Γ h pr e ep sm hg A u u = ‖sv u‖^2 := by
  change inner ℝ (sv u) (sv u) = ‖sv u‖ ^ 2
  exact real_inner_self_eq_norm_sq _

theorem mass_symmetric (u v : H) :
    massForm Γ h pr e ep sm hg A u v = massForm Γ h pr e ep sm hg A v u := by
  change inner ℝ (sv u) (sv v) = inner ℝ (sv v) (sv u)
  exact real_inner_comm _ _

theorem energy_apply (u v : H) : energyForm Γ h pr e ep sm hg A u v =
    ThinPartSourceOperator.dirichlet Γ h pr e ep sm hg A u v := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI : IsFiniteMeasure ν := ThinPartUniformizingAction.finite_volume Γ h ha
  change inner ℝ (E u) (E v) -
    inner ℝ (ThinPartAmbientCentering.valueLinear A ha (E u))
      (ThinPartAmbientCentering.valueLinear A ha (E v)) = _
  rw [ThinPartAmbientCentering.valueLinear_apply,ThinPartAmbientCentering.valueLinear_apply]
  exact (ThinPartSourceOperator.dirichlet_pull Γ h pr e ep sm hg A u v).symm

theorem energy_symmetric (u v : H) :
    energyForm Γ h pr e ep sm hg A u v = energyForm Γ h pr e ep sm hg A v u := by
  change inner ℝ (E u) (E v) - inner ℝ _ _ = inner ℝ (E v) (E u) - inner ℝ _ _
  rw [real_inner_comm (E u) (E v),real_inner_comm (ThinPartAmbientCentering.valueLinear A ha (E u))]

theorem energy_nonneg (u : H) : 0 ≤ energyForm Γ h pr e ep sm hg A u u := by
  rw [energy_apply,ThinPartSourceOperator.dirichlet_pull Γ h pr e ep sm hg A]
  exact ThinPartAmbientResolvent.dirichlet_nonneg A ha (E u)

theorem energy_one (u : H) : energyForm Γ h pr e ep sm hg A (one Γ h pr e ep sm hg A) u = 0 := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI : IsFiniteMeasure ν := ThinPartUniformizingAction.finite_volume Γ h ha
  rw [energy_apply,ThinPartSourceOperator.dirichlet_pull Γ h pr e ep sm hg A]
  change ThinPartAmbientResolvent.dirichlet A ha (E ((E).symm _)) (E u) = 0
  rw [LinearEquiv.apply_symm_apply]
  exact ThinPartAmbientResolvent.dirichlet_constant A ha 1 (E u)

/-- Actual constant pairing is the original-volume first moment. -/
theorem mass_one (u : H) : massForm Γ h pr e ep sm hg A (one Γ h pr e ep sm hg A) u =
    ∫ y, sv u y ∂μ := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI : IsFiniteMeasure ν := ThinPartUniformizingAction.finite_volume Γ h ha
  have ho : U (sv (one Γ h pr e ep sm hg A)) = ThinPartAmbientCentering.constantValue (h := h) 1 := by
    rw [← ThinPartSourceOperator.value_pull Γ h pr e ep sm hg A]
    change ThinPartAmbientScalarH1.value A ha (E ((E).symm _)) = _
    rw [LinearEquiv.apply_symm_apply,ThinPartAmbientCentering.constant_value]
  calc
    _ = inner ℝ (U (sv (one Γ h pr e ep sm hg A))) (U (sv u)) := ((U).inner_map_map _ _).symm
    _ = inner ℝ (ThinPartAmbientCentering.constantValue (h := h) 1)
        (ThinPartAmbientScalarH1.value A ha (E u)) := by
      rw [ho,← ThinPartSourceOperator.value_pull Γ h pr e ep sm hg A]
    _ = ∫ q, ThinPartAmbientScalarH1.value A ha (E u) q ∂ν := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ThinPartAmbientCentering.constantValue_ae (h := h) 1] with q hq
      rw [hq]; simp
    _ = ∫ y, sv u y ∂μ := by
      rw [ThinPartSourceOperator.value_pull Γ h pr e ep sm hg A]
      exact ThinPartSourceThin.integral_pull Γ h pr e ep sm hg (sv u)

/-- Positive total mass is derived from actual finite positive metric volume. -/
theorem mass_one_pos : 0 < massForm Γ h pr e ep sm hg A (one Γ h pr e ep sm hg A)
    (one Γ h pr e ep sm hg A) := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI : IsFiniteMeasure ν := ThinPartUniformizingAction.finite_volume Γ h ha
  have ho : U (sv (one Γ h pr e ep sm hg A)) = ThinPartAmbientCentering.constantValue (h := h) 1 := by
    rw [← ThinPartSourceOperator.value_pull Γ h pr e ep sm hg A]
    change ThinPartAmbientScalarH1.value A ha (E ((E).symm _)) = _
    rw [LinearEquiv.apply_symm_apply,ThinPartAmbientCentering.constant_value]
  rw [mass_diag,← (U).norm_map,ho,ThinPartAmbientCentering.constantValue_norm_sq]
  simpa using ThinPartAmbientCentering.area_pos (h := h) ha


/-- Centering uses the actual first moment and total mass, and stays in full H1. -/
theorem centered_mean_zero (u : H) :
    ∫ y, sv (SchurMass.center (massForm Γ h pr e ep sm hg A)
      (one Γ h pr e ep sm hg A) u) y ∂μ = 0 := by
  rw [← mass_one]
  exact SchurMass.centered_orthogonal _ _ (ne_of_gt (mass_one_pos Γ h pr e ep sm hg A)) u

/-- Actual mean removal does not change the metric gradient energy. -/
theorem centered_energy (u : H) :
    energyForm Γ h pr e ep sm hg A
      (SchurMass.center (massForm Γ h pr e ep sm hg A) (one Γ h pr e ep sm hg A) u)
      (SchurMass.center (massForm Γ h pr e ep sm hg A) (one Γ h pr e ep sm hg A) u) =
    energyForm Γ h pr e ep sm hg A u u :=
  SchurMass.energy_center _ _ _ (energy_symmetric Γ h pr e ep sm hg A)
    (energy_one Γ h pr e ep sm hg A) u

/-- The actual centered denominator retains the square of the original-volume first moment. -/
theorem centered_mass (u : H) :
    SchurMass.form (massForm Γ h pr e ep sm hg A) (one Γ h pr e ep sm hg A) u u =
      ‖sv u‖ ^ 2 - (∫ y, sv u y ∂μ) ^ 2 /
        massForm Γ h pr e ep sm hg A (one Γ h pr e ep sm hg A) (one Γ h pr e ep sm hg A) := by
  rw [SchurMass.form_apply _ _ (mass_symmetric Γ h pr e ep sm hg A)
    (ne_of_gt (mass_one_pos Γ h pr e ep sm hg A)),mass_diag,mass_one]
  ring

/-- The source's intrinsic lambda1 supplies the full-H1 variational input; it is not assumed. -/
theorem variational (u : H) (hm : massForm Γ h pr e ep sm hg A (one Γ h pr e ep sm hg A) u = 0) :
    ThinPartIntrinsicSpectrum.lambda1 (M := M) * massForm Γ h pr e ep sm hg A u u ≤
      energyForm Γ h pr e ep sm hg A u u := by
  rw [mass_one] at hm
  rw [mass_diag,energy_apply,ThinPartIntrinsicSpectrum.lambda1_eq_firstValue Γ h pr e ep sm hg A]
  exact ThinPartSourceThin.firstValue_bound Γ h pr e ep sm hg A u hm

/-- A concrete minorant deficit bounds the actual intrinsic eigenvalue, without hvar. -/
theorem strict_decrease (N : H →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (hN : ∀ u v, N u v = N v u) (hT : 0 < N (one Γ h pr e ep sm hg A) (one Γ h pr e ep sm hg A))
    (hdom : ∀ u, N u u ≤ massForm Γ h pr e ep sm hg A u u)
    (Λ : ℝ) (hΛ : 0 < Λ) (u : H)
    (hdef : energyForm Γ h pr e ep sm hg A u u - Λ * SchurMass.form N (one Γ h pr e ep sm hg A) u u < 0) :
    ThinPartIntrinsicSpectrum.lambda1 (M := M) < Λ :=
  (SchurMass.strict_decrease_of_deficit N (massForm Γ h pr e ep sm hg A)
    (energyForm Γ h pr e ep sm hg A) (one Γ h pr e ep sm hg A) hN hT hdom
    (energy_symmetric Γ h pr e ep sm hg A) (energy_one Γ h pr e ep sm hg A)
    (energy_nonneg Γ h pr e ep sm hg A) _ Λ (variational Γ h pr e ep sm hg A) hΛ u hdef).2.2

/-- The actual metric variational principle closes the corrected-triple trace step. -/
theorem strict_decrease_of_trace {ι : Type*} [Fintype ι]
    (N : H →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (hN : ∀ u v, N u v = N v u) (hT : 0 < N (one Γ h pr e ep sm hg A) (one Γ h pr e ep sm hg A))
    (hdom : ∀ u, N u u ≤ massForm Γ h pr e ep sm hg A u u)
    (Λ : ℝ) (hΛ : 0 < Λ) (trial : ι → H)
    (htrace : ∑ i, (energyForm Γ h pr e ep sm hg A (trial i) (trial i) -
      Λ * SchurMass.form N (one Γ h pr e ep sm hg A) (trial i) (trial i)) < 0) :
    ThinPartIntrinsicSpectrum.lambda1 (M := M) < Λ :=
  SchurMass.strict_decrease_of_trace N (massForm Γ h pr e ep sm hg A)
    (energyForm Γ h pr e ep sm hg A) (one Γ h pr e ep sm hg A) hN hT hdom
    (energy_symmetric Γ h pr e ep sm hg A) (energy_one Γ h pr e ep sm hg A)
    (energy_nonneg Γ h pr e ep sm hg A) _ Λ (variational Γ h pr e ep sm hg A) hΛ trial htrace

/-- Consume a positive centered Rayleigh witness from C on the actual source domain. -/
theorem strict_decrease_of_rayleigh (N : H →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (hN : ∀ u v, N u v = N v u)
    (hT : 0 < N (one Γ h pr e ep sm hg A) (one Γ h pr e ep sm hg A))
    (hdom : ∀ u, N u u ≤ massForm Γ h pr e ep sm hg A u u)
    (Λ : ℝ) (hΛ : 0 < Λ) (u : H)
    (hm : 0 < SchurMass.form N (one Γ h pr e ep sm hg A) u u)
    (hr : energyForm Γ h pr e ep sm hg A u u /
      SchurMass.form N (one Γ h pr e ep sm hg A) u u < Λ) :
    ThinPartIntrinsicSpectrum.lambda1 (M := M) < Λ := by
  apply strict_decrease Γ h pr e ep sm hg A N hN hT hdom Λ hΛ u
  have hh := (div_lt_iff₀ hm).mp hr
  linarith

/-- Specialize the existing uniform cone/kernel mechanism to actual metric energy,
actual full H1 trials and dominated mass minorants. No variational premise remains. -/
theorem two_region_strict_decrease
    {V n : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype n] [DecidableEq n] [Nonempty n]
    (b : OrthonormalBasis n ℝ V) (Tc Tk : V →ₗ[ℝ] H)
    (Nc Nk L H₂ H₃ H₄ : H →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (hsymc : ∀ u v, Nc u v = Nc v u) (hsymk : ∀ u v, Nk u v = Nk v u)
    (hTc : 0 < Nc (one Γ h pr e ep sm hg A) (one Γ h pr e ep sm hg A))
    (hTk : 0 < Nk (one Γ h pr e ep sm hg A) (one Γ h pr e ep sm hg A))
    (hdomc : ∀ u, Nc u u ≤ massForm Γ h pr e ep sm hg A u u)
    (hdomk : ∀ u, Nk u u ≤ massForm Γ h pr e ep sm hg A u u)
    (Λ : ℝ) (hΛ : 0 < Λ)
    {t X Y η κ a m n₀ d α β γ e₂ e₃ W R : ℝ}
    (ht : 0 < t) (htR : t ≤ R) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hunit : X ^ 2 + Y ^ 2 = 1) (hη : 0 ≤ η) (hκ : 0 < κ)
    (hκbound : κ ^ 2 * (1 + η ^ 2) ≤ η ^ 2)
    (hlinear : 0 ≤ a) (hn : 0 ≤ n₀) (hd : 0 < d)
    (hmargin : d * (1 + η ^ 2) ≤ m - n₀ * η ^ 2)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (he₃ : 0 ≤ e₃) (hW : 0 ≤ W)
    (hconeRadius : α * R + β * R ^ 2 + γ * R ^ 3 < a * κ)
    (hkernelRadius : e₂ + e₃ * R + W * R ^ 2 < d)
    (hL : ∀ u v, L u v = L v u)
    (hsmall : ∃ i, (TestForms.matrix_isHermitian b Tc L hL).eigenvalues i ≤ -(a * Y * t))
    (hdecomp : (energyForm Γ h pr e ep sm hg A -
      Λ • SchurMass.form Nc (one Γ h pr e ep sm hg A)).compl₁₂ Tc Tc =
        (L + H₂ + H₃ + H₄).compl₁₂ Tc Tc)
    (h₂ : ∀ u, ‖u‖ = 1 → H₂ (Tc u) (Tc u) ≤ α * t ^ 2)
    (h₃ : ∀ u, ‖u‖ = 1 → H₃ (Tc u) (Tc u) ≤ β * t ^ 3)
    (h₄ : ∀ u, ‖u‖ = 1 → H₄ (Tc u) (Tc u) ≤ γ * t ^ 4)
    (htrace : Y < η * X →
      (TestForms.matrix b Tk (energyForm Γ h pr e ep sm hg A) -
        Λ • TestForms.matrix b Tk (SchurMass.form Nk (one Γ h pr e ep sm hg A))).trace ≤
      (-m * X ^ 2 + n₀ * Y ^ 2 + e₂) * t ^ 2 + e₃ * t ^ 3 + W * t ^ 4) :
    ThinPartIntrinsicSpectrum.lambda1 (M := M) < Λ := by
  obtain hc | hk := TestForms.two_region_form_witness b Tc Tk
    (energyForm Γ h pr e ep sm hg A)
    (SchurMass.form Nc (one Γ h pr e ep sm hg A))
    (SchurMass.form Nk (one Γ h pr e ep sm hg A)) L H₂ H₃ H₄ Λ hΛ
    (energy_nonneg Γ h pr e ep sm hg A)
    ht htR hX hY hunit hη hκ hκbound hlinear hn hd hmargin hα hβ hγ he₃ hW
    hconeRadius hkernelRadius hL hsmall hdecomp h₂ h₃ h₄ htrace
  · obtain ⟨u, _, hm, hr⟩ := hc
    exact strict_decrease_of_rayleigh Γ h pr e ep sm hg A Nc hsymc hTc hdomc Λ hΛ (Tc u) hm hr
  · obtain ⟨i, hm, hr⟩ := hk
    exact strict_decrease_of_rayleigh Γ h pr e ep sm hg A Nk hsymk hTk hdomk Λ hΛ (Tk (b i)) hm hr
end Bolza.LocalMaximalitySourceRayleigh
