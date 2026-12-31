/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalitySourceMeanZero
public import Bolza.Coercive
public import Bolza.LocalMaximalitySourceCoercive
public import Bolza.LocalMaximalityRealL2Section

/-! Actual source H1 mass, metric energy and intrinsic spectral comparison.
The variational inequality is derived, not supplied as a correctness premise. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalitySourceShifted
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
/-- Bounded actual full-H1 value inclusion, for the actual graph norm. -/
theorem value_bound (u : H) : ‖sv u‖≤‖u‖ := by
  have hn := LocalMaximalitySourceMeanZero.graph_norm_energy Γ h pr e ep sm hg A u
  rw [mass_diag] at hn
  nlinarith [energy_nonneg Γ h pr e ep sm hg A u,norm_nonneg (sv u),norm_nonneg u]

def valueInclusion : H →L[ℝ] Lp ℝ 2 μ :=
  (valueLinear Γ h pr e ep sm hg A).mkContinuous 1 (by
    intro u
    change ‖sv u‖ ≤ 1*‖u‖
    simpa only [one_mul] using value_bound Γ h pr e ep sm hg A u)

theorem mass_bound (u v : H) : |M0 u v|≤‖u‖*‖v‖ := by
  change |inner ℝ (sv u) (sv v)|≤_
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (value_bound Γ h pr e ep sm hg A u)
      (value_bound Γ h pr e ep sm hg A v) (norm_nonneg _) (norm_nonneg _))

def boundedMass : H →L[ℝ] H →L[ℝ] ℝ :=
  (M0).mkContinuous₂ 1 (by
    intro u v
    simpa only [Real.norm_eq_abs,one_mul] using mass_bound Γ h pr e ep sm hg A u v)

/-- The actual shifted reference form is coercive on FULL H1, including constants. -/
def reference : CoerciveForm H where
  form := LocalMaximalitySourceCoercive.boundedEnergy Γ h pr e ep sm hg A +
    (2 : ℝ) • boundedMass Γ h pr e ep sm hg A
  c := 1
  c_pos := by norm_num
  coercive := by
    intro u
    have hn := LocalMaximalitySourceMeanZero.graph_norm_energy Γ h pr e ep sm hg A u
    have hm : 0≤M0 u u := by rw [mass_diag]; positivity
    change 1*‖u‖*‖u‖≤D0 u u+2*M0 u u
    nlinarith

theorem reference_apply (u v : H) : (reference Γ h pr e ep sm hg A).form u v=D0 u v+2*M0 u v := rfl

theorem reference_symmetric (u v : H) :
    (reference Γ h pr e ep sm hg A).form u v=(reference Γ h pr e ep sm hg A).form v u := by
  rw [reference_apply,reference_apply,energy_symmetric Γ h pr e ep sm hg A u v,
    mass_symmetric Γ h pr e ep sm hg A u v]

theorem mass_integral (u v : H) : M0 u v=∫ p,sv u p*sv v p ∂μ := by
  change inner ℝ (sv u) (sv v)=_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [] with p
  simp [RCLike.inner_apply,mul_comm]

/-- The actual L2 load acts on every actual source H1 value. -/
def load (f : Lp ℝ 2 μ) : H →L[ℝ] ℝ :=
  ((InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)) f).comp (valueInclusion Γ h pr e ep sm hg A)

theorem load_apply (f : Lp ℝ 2 μ) (v : H) :
    Integrable (fun p => f p*sv v p) μ ∧ load Γ h pr e ep sm hg A f v=∫ p,f p*sv v p ∂μ := by
  refine ⟨(Lp.memLp f).integrable_mul (Lp.memLp (sv v)),?_⟩
  change inner ℝ f (sv v)=_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [] with p
  simp [RCLike.inner_apply,mul_comm]

theorem reference_weak (f : Lp ℝ 2 μ) (v : H) :
    let u := (reference Γ h pr e ep sm hg A).solve (load Γ h pr e ep sm hg A f)
    ThinPartSourceOperator.dirichlet Γ h pr e ep sm hg A u v+
      2*(∫ p,sv u p*sv v p ∂μ)=∫ p,f p*sv v p ∂μ := by
  have hweak := (reference Γ h pr e ep sm hg A).solve_weak (load Γ h pr e ep sm hg A f) v
  rw [reference_apply,energy_apply,mass_integral,(load_apply Γ h pr e ep sm hg A f v).2] at hweak
  exact hweak

/-- The actual constant is admitted and has positive shifted energy. -/
theorem constant_positive :
    0<(reference Γ h pr e ep sm hg A).form one one := by
  rw [reference_apply,energy_one]
  have hpos := mass_one_pos Γ h pr e ep sm hg A
  linarith

/-- One pointwise-linear scalar section agrees with actual source values AE. -/
theorem value_section : ∃ e : H →ₗ[ℝ] (M → ℝ),
    (∀ u,MemLp (e u) 2 μ) ∧ (∀ u,e u =ᵐ[μ] sv u) :=
  LocalMaximalityRealL2Section.admission μ (valueLinear Γ h pr e ep sm hg A)
end Bolza.LocalMaximalitySourceShifted
run_cmd do
  for n in [``Bolza.LocalMaximalitySourceShifted.value_bound,
      ``Bolza.LocalMaximalitySourceShifted.valueInclusion,
      ``Bolza.LocalMaximalitySourceShifted.mass_bound,
      ``Bolza.LocalMaximalitySourceShifted.boundedMass,
      ``Bolza.LocalMaximalitySourceShifted.reference,
      ``Bolza.LocalMaximalitySourceShifted.reference_apply,
      ``Bolza.LocalMaximalitySourceShifted.reference_symmetric,
      ``Bolza.LocalMaximalitySourceShifted.mass_integral,
      ``Bolza.LocalMaximalitySourceShifted.load,
      ``Bolza.LocalMaximalitySourceShifted.load_apply,
      ``Bolza.LocalMaximalitySourceShifted.reference_weak,
      ``Bolza.LocalMaximalitySourceShifted.constant_positive,
      ``Bolza.LocalMaximalitySourceShifted.value_section] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
