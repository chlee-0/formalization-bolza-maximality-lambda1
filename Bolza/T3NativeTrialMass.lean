/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.T3NativeTrialFrame

/-! Positive mass of the actual trial components.

* `mass_pos`: on the SAME G, a full-H1 element u with `value u =ᵐ component n` has
  `0 < M0n u u` as soon as `component n` is nonzero at ONE point. The proof uses continuity of
  the component and positivity of the native volume on nonempty open sets
  (`ThinPartSourceVolume.metricVolume_open_positive`); no numerical input is used.
* `basic_component_infinity`: for the one-term coefficients (one index, coefficient 1,
  a = b = 0, no branch factors) component 0 is −1 at the added point `infinity`.
* `basic_mass_pos`: for those coefficients every admitted component-0 element has positive
  mass. This discharges the mass premise of `T3NativeTrialFrame.native_trial_hypotheses` for
  that choice. It does NOT give the energy bound `∑ D0n ≤ 3 U m`; the manuscript trial
  coefficients and their numerical energy bound remain separate inputs. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.T3NativeTrialMass
open Set Topology Filter Bundle MeasureTheory
open scoped Manifold ContDiff UpperHalfPlane ENNReal InnerProductSpace
open GluedCurve ThinPartFermi GeneratorTransport T3NativeTrialLaws

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)

/-- The one-term coefficient choice. -/
def basicCoef : Unit → ℝ := fun _ => 1
def basicPow : Unit → ℕ := fun _ => 0
def basicFactor : Unit → Fin 2 := fun _ => 0

theorem basic_component_infinity :
    component (Finset.univ : Finset Unit) basicCoef basicPow basicPow basicFactor basicFactor 0
      infinity = -1 := by
  have hs : (SphereMarking.surface infinity : SphereMarking.Ambient) = -SphereMarking.axis 2 :=
    SphereMarking.surface_infinity
  have hv : (SphereMarking.surface infinity : SphereMarking.Ambient) 2 = -1 := by
    rw [hs]
    simp [SphereMarking.axis, PiLp.single_apply, Pi.single_apply]
  simp only [component, EquivariantTrial.trial, EquivariantTrial.basis,
    EquivariantTrial.component, SphereGeneratorAction.coordinates, basicCoef, basicPow,
    basicFactor, Finset.univ_unique, Finset.sum_singleton]
  simp [hv]

variable (G : WPNativeBolzaEvaluation.Geometry)
  (A : ThinPartAmbientL2.Cover G.group G.disjoint)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC:=G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "μN" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "H0" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "sv" => ThinPartSourceH1.value G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "M0n" => LocalMaximalitySourceRayleigh.massForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A

/-- A component that is nonzero at one point has positive native mass. -/
theorem mass_pos {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ)
    (c d : J → Fin 2) (n : Fin 3) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
          G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    ∀ u : H0, (∀ᵐ p ∂μN, (sv u : Space → ℝ) p = component s coef a b c d n p) →
      ∀ p0 : Space, component s coef a b c d n p0 ≠ 0 → 0 < M0n u u := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  intro u hu p0 hp0
  rw [LocalMaximalitySourceRayleigh.mass_diag]
  apply pow_pos
  apply norm_pos_iff.2
  intro h0
  have hz : ∀ᵐ p ∂μN, component s coef a b c d n p = 0 := by
    rw [h0] at hu
    filter_upwards [hu, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μN)] with p h1 h2
    rw [← h1, h2]
    rfl
  have hU : IsOpen {p : Space | component s coef a b c d n p ≠ 0} :=
    isOpen_ne_fun (component_smooth s coef a b c d n).continuous continuous_const
  have hpos := ThinPartSourceVolume.metricVolume_open_positive G.group G.disjoint G.projection
    G.quotient G.projection_eq G.localDiffeo HG {p : Space | component s coef a b c d n p ≠ 0}
    hU ⟨p0, hp0⟩
  exact absurd (ae_iff.1 hz) hpos.ne'

/-- For the one-term coefficients the admitted component-0 element has positive mass. -/
theorem basic_mass_pos :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
          G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    ∀ u : H0, (∀ᵐ p ∂μN, (sv u : Space → ℝ) p = component (Finset.univ : Finset Unit)
        basicCoef basicPow basicPow basicFactor basicFactor 0 p) → 0 < M0n u u := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  intro u hu
  exact mass_pos G A _ _ _ _ _ _ 0 u hu infinity (by rw [basic_component_infinity]; norm_num)

end Bolza.T3NativeTrialMass

run_cmd do
  for n in [``Bolza.T3NativeTrialMass.basicCoef,
      ``Bolza.T3NativeTrialMass.basicPow,
      ``Bolza.T3NativeTrialMass.basicFactor,
      ``Bolza.T3NativeTrialMass.basic_component_infinity,
      ``Bolza.T3NativeTrialMass.mass_pos,
      ``Bolza.T3NativeTrialMass.basic_mass_pos] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.T3NativeTrialMass.basicCoef
#print axioms Bolza.T3NativeTrialMass.basicPow
#print axioms Bolza.T3NativeTrialMass.basicFactor
#print axioms Bolza.T3NativeTrialMass.basic_component_infinity
#print axioms Bolza.T3NativeTrialMass.mass_pos
#print axioms Bolza.T3NativeTrialMass.basic_mass_pos
