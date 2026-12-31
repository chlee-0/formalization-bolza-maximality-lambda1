/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalitySourceRayleigh

/-! Actual source H1 mass, metric energy and intrinsic spectral comparison.
The variational inequality is derived, not supplied as a correctness premise. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalitySourceMeanZero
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

/-- The actual unnormalized first moment is continuous for the actual GRAPH norm. -/
def meanMap : H →L[ℝ] ℝ := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI : IsFiniteMeasure ν := ThinPartUniformizingAction.finite_volume Γ h ha
  exact (ThinPartAmbientPoincare.integralMap (h := h)).comp
    ((ThinPartAmbientResolvent.inclusion A ha).comp
      (ThinPartSourceH1.h1Isometry Γ h pr e ep sm hg A).toContinuousLinearEquiv.toContinuousLinearMap)

/-- Its value is the first moment for the OWN original source metric volume. -/
theorem meanMap_apply (u : H) : meanMap Γ h pr e ep sm hg A u = ∫ y,sv u y ∂μ := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI : IsFiniteMeasure ν := ThinPartUniformizingAction.finite_volume Γ h ha
  change ThinPartAmbientPoincare.integralMap
    (ThinPartAmbientResolvent.inclusion A ha (E u)) = _
  rw [ThinPartAmbientPoincare.integralMap_apply,ThinPartAmbientResolvent.inclusion_apply]
  change (∫ q,U (sv u) q ∂ν)=_
  exact ThinPartSourceThin.integral_pull Γ h pr e ep sm hg (sv u)

/-- The baseline mean-zero space is a subspace of the EXISTING actual H1 graph. -/
def meanZero : Submodule ℝ H := (meanMap Γ h pr e ep sm hg A).ker

theorem meanZero_iff (u : H) : u ∈ meanZero Γ h pr e ep sm hg A ↔ (∫ y,sv u y ∂μ)=0 := by
  change meanMap Γ h pr e ep sm hg A u=0 ↔ _
  rw [meanMap_apply]

/-- Closure is for the actual source graph topology, not an inherited L2 topology. -/
theorem meanZero_closed : IsClosed (meanZero Γ h pr e ep sm hg A : Set H) := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI : IsFiniteMeasure ν := ThinPartUniformizingAction.finite_volume Γ h ha
  let V := (ThinPartAmbientResolvent.inclusion A ha).comp
    (ThinPartSourceH1.h1Isometry Γ h pr e ep sm hg A).toContinuousLinearEquiv.toContinuousLinearMap
  change IsClosed (V ⁻¹' (ThinPartAmbientFirstEigenvalue.meanZero (h := h) : Set _))
  exact (ThinPartAmbientFirstEigenvalue.meanZero_closed (h := h)).preimage V.continuous

/-- The closed actual mean-zero graph is complete for its inherited GRAPH norm. -/
theorem meanZero_complete : CompleteSpace (meanZero Γ h pr e ep sm hg A) :=
  (meanZero_closed Γ h pr e ep sm hg A).isComplete.completeSpace_coe

/-- The actual compact hyperbolic source supplies a nonzero mean-zero graph value. -/
theorem meanZero_nontrivial : Nontrivial (meanZero Γ h pr e ep sm hg A) := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI : IsFiniteMeasure ν := ThinPartUniformizingAction.finite_volume Γ h ha
  obtain ⟨u,hu,hm⟩ := ThinPartAmbientFirstEigenvalue.nonzero_meanZero A ha
  let v : H := (E).symm u
  have hvu : U (sv v) = ThinPartAmbientScalarH1.value A ha u := by
    rw [← ThinPartSourceOperator.value_pull Γ h pr e ep sm hg A]
    change ThinPartAmbientScalarH1.value A ha (E ((E).symm u)) = _
    rw [LinearEquiv.apply_symm_apply]
  have hv : v ∈ meanZero Γ h pr e ep sm hg A := by
    rw [meanZero_iff,← ThinPartSourceThin.integral_pull Γ h pr e ep sm hg (sv v),hvu]
    exact (ThinPartAmbientFirstEigenvalue.meanZero_iff _).mp hm
  have hvne : v ≠ 0 := by
    intro hzero
    have hu0 : u=0 := by
      have hEq := congrArg (fun w : H => E w) hzero
      simpa only [v,LinearEquiv.apply_symm_apply,map_zero] using hEq
    apply hu
    have hEq := (ThinPartAmbientResolvent.inclusion A ha).map_zero
    simpa only [ThinPartAmbientResolvent.inclusion_apply,← hu0] using hEq
  apply nontrivial_of_ne (⟨v,hv⟩ : meanZero Γ h pr e ep sm hg A) 0
  intro hEq
  exact hvne (congrArg (fun w : meanZero Γ h pr e ep sm hg A => (w : H)) hEq)

/-- The actual graph norm includes mass plus geometric Dirichlet energy. -/
theorem graph_norm_energy (u : H) : ‖u‖^2=M0 u u+D0 u u := by
  rw [mass_diag,energy_apply,ThinPartSourceOperator.dirichlet]
  simpa only [real_inner_self_eq_norm_sq] using
    ThinPartSourceH1.scalar_norm_energy Γ h pr e ep sm hg A u

/-- Actual source Poincare gives baseline Dirichlet coercivity on the complete graph.
Its constant is derived from intrinsic lambda1, not supplied as a spectral bound. -/
theorem graph_coercivity :
    let L := ThinPartIntrinsicSpectrum.lambda1 (M := M)
    0 < L/(1+L) ∧ ∀ u : meanZero Γ h pr e ep sm hg A,
      (L/(1+L))*‖u‖^2 ≤ D0 (u : H) (u : H) := by
  let L := ThinPartIntrinsicSpectrum.lambda1 (M := M)
  have hL : 0<L := by
    change 0 < ThinPartIntrinsicSpectrum.lambda1 (M := M)
    rw [ThinPartIntrinsicSpectrum.lambda1_eq_firstValue Γ h pr e ep sm hg A]
    exact ThinPartSourceThin.firstValue_pos Γ h pr e ep sm hg A
  have hden : 0<1+L := by linarith
  refine ⟨div_pos hL hden,?_⟩
  intro u
  have hm : M0 one (u : H)=0 := by
    rw [mass_one]
    exact (meanZero_iff Γ h pr e ep sm hg A (u : H)).mp u.property
  have hp := variational Γ h pr e ep sm hg A (u : H) hm
  have hn := graph_norm_energy Γ h pr e ep sm hg A (u : H)
  change (L/(1+L))*‖(u : H)‖^2 ≤ _
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hden).mpr
  change L * M0 (u : H) (u : H) ≤ _ at hp
  nlinarith
end Bolza.LocalMaximalitySourceMeanZero
run_cmd do
  for n in [``Bolza.LocalMaximalitySourceMeanZero.meanMap,
      ``Bolza.LocalMaximalitySourceMeanZero.meanMap_apply,
      ``Bolza.LocalMaximalitySourceMeanZero.meanZero,
      ``Bolza.LocalMaximalitySourceMeanZero.meanZero_iff,
      ``Bolza.LocalMaximalitySourceMeanZero.meanZero_closed,
      ``Bolza.LocalMaximalitySourceMeanZero.meanZero_complete,
      ``Bolza.LocalMaximalitySourceMeanZero.meanZero_nontrivial,
      ``Bolza.LocalMaximalitySourceMeanZero.graph_norm_energy,
      ``Bolza.LocalMaximalitySourceMeanZero.graph_coercivity] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    match i with
    | .thmInfo t => if t.value.hasSorry then Lean.throwError m!"{n}: recovery in proof"
    | .defnInfo d => if d.value.hasSorry then Lean.throwError m!"{n}: recovery in definition"
    | _ => Lean.throwError "expected declaration"
