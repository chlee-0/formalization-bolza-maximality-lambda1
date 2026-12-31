/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalitySourceMeanZero
public import Bolza.Coercive

/-! Actual source H1 mass, metric energy and intrinsic spectral comparison.
The variational inequality is derived, not supplied as a correctness premise. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalitySourceCoercive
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
local notation "M0" => LocalMaximalitySourceRayleigh.massForm Γ h pr e ep sm hg A
local notation "D0" => LocalMaximalitySourceRayleigh.energyForm Γ h pr e ep sm hg A
local notation "one" => LocalMaximalitySourceRayleigh.one Γ h pr e ep sm hg A
include ep sm hg
open LocalMaximalitySourceRayleigh

local instance : NormedAddCommGroup H := ThinPartSourceH1.scalarNormedGroup Γ h pr e ep sm hg A
local instance : NormedSpace ℝ H := ThinPartSourceH1.scalarNormedSpace Γ h pr e ep sm hg A
local instance : InnerProductSpace ℝ H := ThinPartSourceH1.scalarInnerProduct Γ h pr e ep sm hg A
local instance : CompleteSpace H := ThinPartSourceH1.scalar_complete Γ h pr e ep sm hg A
local instance : NormedAddCommGroup (ThinPartAmbientScalarH1.ScalarH1 A ha) := ThinPartAmbientScalarH1.scalarNormedGroup A ha
local instance : NormedSpace ℝ (ThinPartAmbientScalarH1.ScalarH1 A ha) := ThinPartAmbientScalarH1.scalarNormedSpace A ha

local instance : InnerProductSpace ℝ (ThinPartAmbientScalarH1.ScalarH1 A ha) := ThinPartAmbientScalarH1.scalarInnerProduct A ha
local notation "W" => LocalMaximalitySourceMeanZero.meanZero Γ h pr e ep sm hg A
local instance : CompleteSpace W := LocalMaximalitySourceMeanZero.meanZero_complete Γ h pr e ep sm hg A

/-- The actual mixed source energy is bounded for the actual graph norm. -/
theorem energy_bound (u v : H) : |D0 u v| ≤ 2 * ‖u‖ * ‖v‖ := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI : IsFiniteMeasure ν := ThinPartUniformizingAction.finite_volume Γ h ha
  have hu := ThinPartAmbientScalarH1.value_bound A ha (E u)
  have hv := ThinPartAmbientScalarH1.value_bound A ha (E v)
  have he (w : H) : ‖E w‖=‖w‖ := (ThinPartSourceH1.h1Isometry Γ h pr e ep sm hg A).norm_map w
  change |inner ℝ (E u) (E v) - inner ℝ (ThinPartAmbientCentering.valueLinear A ha (E u))
    (ThinPartAmbientCentering.valueLinear A ha (E v))| ≤ _
  rw [ThinPartAmbientCentering.valueLinear_apply,ThinPartAmbientCentering.valueLinear_apply]
  calc
    _ ≤ |inner ℝ (E u) (E v)| + |inner ℝ (ThinPartAmbientScalarH1.value A ha (E u))
      (ThinPartAmbientScalarH1.value A ha (E v))| := abs_sub _ _
    _ ≤ ‖E u‖*‖E v‖ + ‖ThinPartAmbientScalarH1.value A ha (E u)‖*
      ‖ThinPartAmbientScalarH1.value A ha (E v)‖ := add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ ‖E u‖*‖E v‖ + ‖E u‖*‖E v‖ := add_le_add_right
      (mul_le_mul hu hv (norm_nonneg _) (norm_nonneg _)) _
    _ = _ := by rw [he u,he v]; ring

/-- Bounded source Dirichlet form with the actual graph norms. -/
def boundedEnergy : H →L[ℝ] H →L[ℝ] ℝ :=
  (D0).mkContinuous₂ 2 (fun u v => by simpa only [Real.norm_eq_abs] using energy_bound Γ h pr e ep sm hg A u v)

theorem boundedEnergy_apply (u v : H) : boundedEnergy Γ h pr e ep sm hg A u v=D0 u v := rfl

/-- The actual baseline mean-zero Dirichlet form feeds the existing A inverse. -/
def reference : CoerciveForm W where
  form := ((D0).compl₁₂ (W).subtype (W).subtype).mkContinuous₂ 2 (fun u v => by
    change |D0 (u : H) (v : H)| ≤ 2 * ‖(u : H)‖ * ‖(v : H)‖
    exact energy_bound Γ h pr e ep sm hg A (u : H) (v : H))
  c := ThinPartIntrinsicSpectrum.lambda1 (M := M)/(1+ThinPartIntrinsicSpectrum.lambda1 (M := M))
  c_pos := (LocalMaximalitySourceMeanZero.graph_coercivity Γ h pr e ep sm hg A).1
  coercive := by
    intro u
    have hc := (LocalMaximalitySourceMeanZero.graph_coercivity Γ h pr e ep sm hg A).2 u
    change (ThinPartIntrinsicSpectrum.lambda1 (M := M)/(1+ThinPartIntrinsicSpectrum.lambda1 (M := M))) *
      (@norm H (ThinPartSourceH1.scalarNormedGroup Γ h pr e ep sm hg A).toNorm (u : H))^2 ≤ D0 (u : H) (u : H) at hc
    change (ThinPartIntrinsicSpectrum.lambda1 (M := M)/(1+ThinPartIntrinsicSpectrum.lambda1 (M := M))) *
      (@norm H (ThinPartSourceH1.scalarNormedGroup Γ h pr e ep sm hg A).toNorm (u : H)) *
      (@norm H (ThinPartSourceH1.scalarNormedGroup Γ h pr e ep sm hg A).toNorm (u : H)) ≤ D0 (u : H) (u : H)
    simpa only [pow_two,mul_assoc] using hc

theorem reference_apply (u v : W) : (reference Γ h pr e ep sm hg A).form u v=D0 (u : H) (v : H) := rfl

/-- Actual baseline weak solutions, with their graph-dual estimate. -/
theorem reference_solve (ell : StrongDual ℝ W) :
    (∀ v : W,D0 ((reference Γ h pr e ep sm hg A).solve ell : H) (v : H)=ell v) ∧
    ‖(reference Γ h pr e ep sm hg A).solve ell‖ ≤
      ‖ell‖ / (ThinPartIntrinsicSpectrum.lambda1 (M := M)/(1+ThinPartIntrinsicSpectrum.lambda1 (M := M))) :=
  by
    refine ⟨?_,(reference Γ h pr e ep sm hg A).norm_solve_le ell⟩
    intro v
    rw [← reference_apply]
    exact (reference Γ h pr e ep sm hg A).solve_weak ell v
end Bolza.LocalMaximalitySourceCoercive
run_cmd do
  for n in [``Bolza.LocalMaximalitySourceCoercive.energy_bound,
      ``Bolza.LocalMaximalitySourceCoercive.boundedEnergy,
      ``Bolza.LocalMaximalitySourceCoercive.boundedEnergy_apply,
      ``Bolza.LocalMaximalitySourceCoercive.reference,
      ``Bolza.LocalMaximalitySourceCoercive.reference_apply,
      ``Bolza.LocalMaximalitySourceCoercive.reference_solve] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    match i with
    | .thmInfo t => if t.value.hasSorry then Lean.throwError m!"{n}: recovery in proof"
    | .defnInfo d => if d.value.hasSorry then Lean.throwError m!"{n}: recovery in definition"
    | _ => Lean.throwError "expected declaration"
