/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.T3NativeWPUnits
public import Bolza.LocalMaximalitySourceRayleigh

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace Bolza.T3JointNativeForms
open Complex Set Topology Filter Bundle MeasureTheory
open scoped ContDiff Manifold UpperHalfPlane ENNReal InnerProductSpace
open GluedCurve WPNativeBolzaEvaluation
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold
variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "H0" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "mu0" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "VAL" => ThinPartSourceH1.value G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "GRAD" => ThinPartSourceH1.gradient G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "M0" => LocalMaximalitySourceRayleigh.massForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "D0" => LocalMaximalitySourceRayleigh.energyForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A

/-- The scalar corrector uses the SAME positive native K as the WP direction. -/
def nativeCorrectorValue (x : Fin 3 → ℝ) (i : Fin 3) : Space → ℝ :=
  T3Corrector.correctorValue (T3NativeWPUnits.weight G) (T3Corrector.DT x) i

theorem nativeCorrectorValue_formula (x : Fin 3 → ℝ) (i : Fin 3) (p : Space) :
    nativeCorrectorValue G x i p=
      -(∑ v : Fin 3,(T3Corrector.dt v*x v)*T3Corrector.chiS v i p)/
        Real.sqrt (2*T3NativeWPUnits.weight G) := rfl

/-- Existing full-H1 real-linear admission, with K instantiated rather than assumed. -/
def nativeCorrector : letI := gR; (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → H0) :=
  T3Corrector.correctorVT G A (T3NativeWPUnits.weight G)

/-- correctorW has no internal DT; its W is half the common native K. -/
theorem nativeCorrector_correctorW (x : Fin 3 → ℝ) :
    letI := gR
    nativeCorrector G A x=
      T3Corrector.correctorW G A (T3NativeWPUnits.weight G/2) (T3Corrector.DT x) := by
  letI := gR
  change T3Corrector.corrector G A (T3NativeWPUnits.weight G) (T3Corrector.DT x)=
    T3Corrector.corrector G A (2*(T3NativeWPUnits.weight G/2)) (T3Corrector.DT x)
  rw [show 2*(T3NativeWPUnits.weight G/2)=T3NativeWPUnits.weight G by ring]

theorem nativeCorrector_ae (x : Fin 3 → ℝ) (i : Fin 3) :
    letI := gR
    ∀ᵐ p ∂mu0,VAL (nativeCorrector G A x i) p=nativeCorrectorValue G x i p := by
  letI := gR
  exact T3Corrector.corrector_ae G A _ (T3Corrector.DT x) i

theorem nativeCorrector_weak (x : Fin 3 → ℝ) (i : Fin 3) :
    letI := gR
    ThinPartSourceH1.IsWeakGradient G.group G.disjoint G.projection G.quotient
      (VAL (nativeCorrector G A x i)) (GRAD (nativeCorrector G A x i)) := by
  letI := gR
  exact T3Corrector.corrector_weak G A _ (T3Corrector.DT x) i

theorem nativeCorrector_gradient (x : Fin 3 → ℝ) (i : Fin 3) :
    letI := gR
    ∀ᵐ p ∂mu0,GRAD (nativeCorrector G A x i) p=
      ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient
        (nativeCorrectorValue G x i) p := by
  letI := gR
  exact T3Corrector.corrector_gradient G A _ (T3Corrector.DT x) i

/-- The actual baseline mass form, not merely a named scalar integral. -/
theorem massForm_smooth (f g : Space → ℝ) (hf : ContMDiff Ir IR ∞ f)
    (hg : ContMDiff Ir IR ∞ g) : letI := gR;
    M0 (T3AxialBaseline.liftSmooth G A f hf) (T3AxialBaseline.liftSmooth G A g hg)=
      ∫ p,f p*g p ∂mu0 := by
  letI := gR
  change inner ℝ (VAL (T3AxialBaseline.liftSmooth G A f hf))
    (VAL (T3AxialBaseline.liftSmooth G A g hg)) = _
  rw [L2.inner_def]
  calc
    _ = ∫ p,VAL (T3AxialBaseline.liftSmooth G A f hf) p*
        VAL (T3AxialBaseline.liftSmooth G A g hg) p ∂mu0 := by
      apply integral_congr_ae
      exact ae_of_all mu0 (fun p => by simp [RCLike.inner_apply,mul_comm])
    _ = _ := T3AxialBaseline.liftSmooth_mass G A f g hf hg

/-- The actual baseline energy form uses the genuine full-H1 weak gradients. -/
theorem energyForm_smooth (f g : Space → ℝ) (hf : ContMDiff Ir IR ∞ f)
    (hg : ContMDiff Ir IR ∞ g) : letI := gR;
    D0 (T3AxialBaseline.liftSmooth G A f hf) (T3AxialBaseline.liftSmooth G A g hg)=
      ∫ p,@inner ℝ (TangentSpace P p) _
        (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient f p)
        (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient g p) ∂mu0 := by
  letI := gR
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection
    G.localDiffeo HG (T3NativeWPCover.surjective G)
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  rw [LocalMaximalitySourceRayleigh.energy_apply]
  exact T3AxialBaseline.liftSmooth_dirichlet G A f g hf hg

theorem nativeCorrector_mass (x : Fin 3 → ℝ) (i : Fin 3)
    (f : Space → ℝ) (hf : ContMDiff Ir IR ∞ f) : letI := gR;
    M0 (nativeCorrector G A x i) (T3AxialBaseline.liftSmooth G A f hf)=
      ∫ p,nativeCorrectorValue G x i p*f p ∂mu0 := by
  letI := gR
  exact massForm_smooth G A _ f
    (T3Corrector.correctorValue_smooth _ (T3Corrector.DT x) i) hf

theorem nativeCorrector_energy (x : Fin 3 → ℝ) (i : Fin 3)
    (f : Space → ℝ) (hf : ContMDiff Ir IR ∞ f) : letI := gR;
    D0 (nativeCorrector G A x i) (T3AxialBaseline.liftSmooth G A f hf)=
      ∫ p,@inner ℝ (TangentSpace P p) _
        (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient
          (nativeCorrectorValue G x i) p)
        (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient f p) ∂mu0 := by
  letI := gR
  exact energyForm_smooth G A _ f
    (T3Corrector.correctorValue_smooth _ (T3Corrector.DT x) i) hf

include A in
theorem nativeCorrector_mass_integrable (x : Fin 3 → ℝ) (i : Fin 3)
    (f : Space → ℝ) (hf : ContMDiff Ir IR ∞ f) : letI := gR;
    Integrable (fun p => nativeCorrectorValue G x i p*f p) mu0 := by
  letI := gR
  exact T3Corrector.mass_integrable G A _ (T3Corrector.DT x) i f hf

include A in
theorem nativeCorrector_energy_integrable (x : Fin 3 → ℝ) (i : Fin 3)
    (f : Space → ℝ) (hf : ContMDiff Ir IR ∞ f) : letI := gR;
    Integrable (fun p => @inner ℝ (TangentSpace P p) _
      (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient
        (nativeCorrectorValue G x i) p)
      (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient f p)) mu0 := by
  letI := gR
  exact T3Corrector.dirichlet_integrable G A _ (T3Corrector.DT x) i f hf

/-- Every pair of corrected directions uses the same native weight and source measure. -/
theorem nativeCorrector_cross_forms (x y : Fin 3 → ℝ) (i j : Fin 3) :
    letI := gR
    M0 (nativeCorrector G A x i) (nativeCorrector G A y j)=
      (∫ p,nativeCorrectorValue G x i p*nativeCorrectorValue G y j p ∂mu0) ∧
    D0 (nativeCorrector G A x i) (nativeCorrector G A y j)=
      (∫ p,@inner ℝ (TangentSpace P p) _
        (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient
          (nativeCorrectorValue G x i) p)
        (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient
          (nativeCorrectorValue G y j) p) ∂mu0) := by
  letI := gR
  exact ⟨nativeCorrector_mass G A x i _
      (T3Corrector.correctorValue_smooth _ (T3Corrector.DT y) j),
    nativeCorrector_energy G A x i _
      (T3Corrector.correctorValue_smooth _ (T3Corrector.DT y) j)⟩

/-- Actual WP field and full-H1 corrector share K=weight G, with different divisors. -/
def joint (x y : Fin 3 → ℝ) :
    letI := gR
    WPNativeBeltramiComplex.fields G.rho × (Fin 3 → H0) :=
  (T3QuadraticDictionary.field G (T3NativeWPUnits.normalizedDirection G x y),
    nativeCorrector G A x)

theorem joint_unit (hS : S_B) (x y : Fin 3 → ℝ)
    (hunit : (∑ n : Fin 3,((x n)^2+(y n)^2))=1) :
    letI := gR
    letI := normedGroup hS G
    ‖(joint G A x y).1‖=1 ∧
      ∀ i : Fin 3,∀ᵐ p ∂mu0,VAL ((joint G A x y).2 i) p=nativeCorrectorValue G x i p := by
  letI := gR
  letI := normedGroup hS G
  exact ⟨T3NativeWPUnits.normalized_native_unit hS G x y hunit,
    fun i => nativeCorrector_ae G A x i⟩

end Bolza.T3JointNativeForms

run_cmd do
  for n in [
    ``Bolza.T3JointNativeForms.nativeCorrectorValue,
    ``Bolza.T3JointNativeForms.nativeCorrectorValue_formula,
    ``Bolza.T3JointNativeForms.nativeCorrector,
    ``Bolza.T3JointNativeForms.nativeCorrector_correctorW,
    ``Bolza.T3JointNativeForms.nativeCorrector_ae,
    ``Bolza.T3JointNativeForms.nativeCorrector_weak,
    ``Bolza.T3JointNativeForms.nativeCorrector_gradient,
    ``Bolza.T3JointNativeForms.massForm_smooth,
    ``Bolza.T3JointNativeForms.energyForm_smooth,
    ``Bolza.T3JointNativeForms.nativeCorrector_mass,
    ``Bolza.T3JointNativeForms.nativeCorrector_energy,
    ``Bolza.T3JointNativeForms.nativeCorrector_mass_integrable,
    ``Bolza.T3JointNativeForms.nativeCorrector_energy_integrable,
    ``Bolza.T3JointNativeForms.nativeCorrector_cross_forms,
    ``Bolza.T3JointNativeForms.joint,
    ``Bolza.T3JointNativeForms.joint_unit] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

set_option pp.proofs true in
#print Bolza.T3JointNativeForms.nativeCorrectorValue
#print axioms Bolza.T3JointNativeForms.nativeCorrectorValue
set_option pp.proofs true in
#print Bolza.T3JointNativeForms.nativeCorrectorValue_formula
#print axioms Bolza.T3JointNativeForms.nativeCorrectorValue_formula
set_option pp.proofs true in
#print Bolza.T3JointNativeForms.nativeCorrector
#print axioms Bolza.T3JointNativeForms.nativeCorrector
set_option pp.proofs true in
#print Bolza.T3JointNativeForms.nativeCorrector_correctorW
#print axioms Bolza.T3JointNativeForms.nativeCorrector_correctorW
set_option pp.proofs true in
#print Bolza.T3JointNativeForms.nativeCorrector_ae
#print axioms Bolza.T3JointNativeForms.nativeCorrector_ae
set_option pp.proofs true in
#print Bolza.T3JointNativeForms.nativeCorrector_weak
#print axioms Bolza.T3JointNativeForms.nativeCorrector_weak
set_option pp.proofs true in
#print Bolza.T3JointNativeForms.nativeCorrector_gradient
#print axioms Bolza.T3JointNativeForms.nativeCorrector_gradient
set_option pp.proofs true in
#print Bolza.T3JointNativeForms.massForm_smooth
#print axioms Bolza.T3JointNativeForms.massForm_smooth
set_option pp.proofs true in
#print Bolza.T3JointNativeForms.energyForm_smooth
#print axioms Bolza.T3JointNativeForms.energyForm_smooth
set_option pp.proofs true in
#print Bolza.T3JointNativeForms.nativeCorrector_mass
#print axioms Bolza.T3JointNativeForms.nativeCorrector_mass
set_option pp.proofs true in
#print Bolza.T3JointNativeForms.nativeCorrector_energy
#print axioms Bolza.T3JointNativeForms.nativeCorrector_energy
set_option pp.proofs true in
#print Bolza.T3JointNativeForms.nativeCorrector_mass_integrable
#print axioms Bolza.T3JointNativeForms.nativeCorrector_mass_integrable
set_option pp.proofs true in
#print Bolza.T3JointNativeForms.nativeCorrector_energy_integrable
#print axioms Bolza.T3JointNativeForms.nativeCorrector_energy_integrable
set_option pp.proofs true in
#print Bolza.T3JointNativeForms.nativeCorrector_cross_forms
#print axioms Bolza.T3JointNativeForms.nativeCorrector_cross_forms
set_option pp.proofs true in
#print Bolza.T3JointNativeForms.joint
#print axioms Bolza.T3JointNativeForms.joint
set_option pp.proofs true in
#print Bolza.T3JointNativeForms.joint_unit
#print axioms Bolza.T3JointNativeForms.joint_unit
