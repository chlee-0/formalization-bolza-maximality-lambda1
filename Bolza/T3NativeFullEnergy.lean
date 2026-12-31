/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.T3NativeH1Coefficient
public import Bolza.LocalMaximalityCurveFullEnergy

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace Bolza.T3NativeFullEnergy
open Complex Set Topology Filter Bundle MeasureTheory
open scoped ContDiff Manifold UpperHalfPlane ENNReal InnerProductSpace ComplexConjugate
open GluedCurve WPNativeBolzaEvaluation

section Mixed
variable {X V : Type*} [MeasurableSpace X] [AddCommGroup V] [Module ℝ V]

theorem weighted_pairing (mu a b : ℂ) :
    inner ℝ ((‖mu‖ : ℂ)*a) ((‖mu‖ : ℂ)*b)=
      ‖mu‖^2*(a*conj b).re := by
  rw [Complex.inner]
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem Q1_apply (vol : Measure X) (D : V →ₗ[ℝ] (X → ℂ))
    (hD : ∀ u,MemLp (D u) 2 vol) (mu : X → ℂ) (k : ℝ)
    (hmu : AEStronglyMeasurable mu vol) (hm : ∀ᵐ p ∂vol,‖mu p‖≤k) (u v : V) :
    GradientForm.l2Form vol D hD mu k hmu hm u v=
      -8*∫ p,(mu p*D u p*D v p).re ∂vol := rfl

theorem Q2_apply (vol : Measure X) (D : V →ₗ[ℝ] (X → ℂ))
    (hD : ∀ u,MemLp (D u) 2 vol) (mu : X → ℂ) (k : ℝ) (hk : 0≤k)
    (hmu : AEStronglyMeasurable mu vol) (hm : ∀ᵐ p ∂vol,‖mu p‖≤k) (u v : V) :
    HigherEnergy.quadratic vol D hD mu k hk hmu hm u v=
      8*∫ p,‖mu p‖^2*(D u p*conj (D v p)).re ∂vol := by
  rw [HigherEnergy.quadratic_apply,NonlinearForm.integralForm_apply]
  have he : (fun p => inner ℝ (HigherEnergy.weighted D mu u p)
      (HigherEnergy.weighted D mu v p))=
      (fun p => ‖mu p‖^2*(D u p*conj (D v p)).re) := by
    funext p
    exact weighted_pairing (mu p) (D u p) (D v p)
  rw [he]
  ring

theorem Q3_apply (vol : Measure X) (D : V →ₗ[ℝ] (X → ℂ))
    (hD : ∀ u,MemLp (D u) 2 vol) (mu : X → ℂ) (k : ℝ) (hk : 0≤k)
    (hmu : AEStronglyMeasurable mu vol) (hm : ∀ᵐ p ∂vol,‖mu p‖≤k) (u v : V) :
    HigherEnergy.cubic vol D hD mu k hk hmu hm u v=
      -8*∫ p,‖mu p‖^2*(mu p*D u p*D v p).re ∂vol :=
  HigherEnergy.cubic_apply vol D hD mu k hk hmu hm u v

theorem products_integrable (vol : Measure X) (D : V →ₗ[ℝ] (X → ℂ))
    (hD : ∀ u,MemLp (D u) 2 vol) (mu : X → ℂ) (k : ℝ) (hk : 0≤k)
    (hmu : AEStronglyMeasurable mu vol) (hm : ∀ᵐ p ∂vol,‖mu p‖≤k) (u v : V) :
    Integrable (fun p => (mu p*D u p*D v p).re) vol ∧
    Integrable (fun p => ‖mu p‖^2*(D u p*conj (D v p)).re) vol ∧
    Integrable (fun p => ‖mu p‖^2*(mu p*D u p*D v p).re) vol := by
  let dw := HigherEnergy.weighted D mu
  have hw := HigherEnergy.weighted_memLp vol D hD mu k hk hmu hm
  refine ⟨GradientForm.variation_integrable hmu hm (hD u) (hD v),?_,?_⟩
  · have hi : Integrable (fun p => inner ℝ (dw u p) (dw v p)) vol := by
      have h : Integrable (fun p => inner ℝ
          ((hw u).toLp (dw u) p) ((hw v).toLp (dw v) p)) vol :=
        L2.integrable_inner ((hw u).toLp (dw u)) ((hw v).toLp (dw v))
      apply h.congr
      filter_upwards [(hw u).coeFn_toLp,(hw v).coeFn_toLp] with p hu hv
      rw [hu,hv]
    apply hi.congr
    exact ae_of_all vol (fun p => weighted_pairing (mu p) (D u p) (D v p))
  · have hi := GradientForm.variation_integrable hmu hm (hw u) (hw v)
    apply hi.congr
    exact ae_of_all vol (fun p => HigherEnergy.cubic_product (mu p) (D u p) (D v p))
end Mixed

local notation "C" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold
variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC:=G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "H0" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "mu0" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "GRAD" => ThinPartSourceH1.gradient G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "RAW" => LocalMaximalityCurveH1Coefficient.raw MeasurableFrame.canonicalCover G.rho
local notation "D0" => LocalMaximalitySourceRayleigh.energyForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "NG" => ThinPartSourceH1.scalarNormedGroup G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "NS" => ThinPartSourceH1.scalarNormedSpace G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "IP" => ThinPartSourceH1.scalarInnerProduct G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A

/-- Reuse full-H1 energy admission, then couple the SAME map to all actual trials. -/
theorem admission : letI := gR; letI : NormedAddCommGroup H0 := NG;
    letI : NormedSpace ℝ H0 := NS; letI : InnerProductSpace ℝ H0 := IP;
    ∃ D : H0 →ₗ[ℝ] (Space → ℂ),∃ hD : ∀ u,MemLp (D u) 2 mu0,
      (∀ u,D u =ᵐ[mu0] RAW (GRAD u)) ∧
      (∀ u,GradientForm.energy mu0 (D u)=D0 u u) ∧
      (∀ u v,NonlinearForm.integralForm mu0 D hD u v=D0 u v) ∧
      (∀ u,GradientForm.energy mu0 (D u)≤‖u‖^2) ∧
      (∀ u v,|NonlinearForm.integralForm mu0 D hD u v|≤‖u‖*‖v‖) ∧
      (∀ (f : Space → ℝ) (hf : ContMDiff C 𝓘(ℝ,ℝ) ∞ f),
        D (T3AxialBaseline.liftSmooth G A f hf) =ᵐ[mu0]
          RAW (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient f)) ∧
      (∀ (x : Fin 3 → ℝ) (i : Fin 3),D (T3JointNativeForms.nativeCorrector G A x i) =ᵐ[mu0]
        RAW (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient
          (T3JointNativeForms.nativeCorrectorValue G x i))) := by
  letI := G.metric
  letI := T3NativeH1Coefficient.metric_continuous G
  letI := gR
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection
    G.localDiffeo HG (T3NativeWPCover.surjective G)
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  letI : NormedAddCommGroup H0 := NG
  letI : NormedSpace ℝ H0 := NS
  letI : InnerProductSpace ℝ H0 := IP
  obtain ⟨D,hD,hAE,he,hform,hbound,hpair⟩ := LocalMaximalityCurveFullEnergy.energy_admission
    MeasurableFrame.canonicalCover G.rho G.compatible G.assembled
    G.projection G.localDiffeo G.pullback G.group G.disjoint G.quotient G.projection_eq A
  exact ⟨D,hD,hAE,he,hform,hbound,hpair,
    fun f hf => (hAE _).trans (T3NativeH1Coefficient.smooth_raw_ae G A f hf),
    fun x i => (hAE _).trans (T3NativeH1Coefficient.corrector_raw_ae G A x i)⟩

/-- The selected coefficient of the actual normalized native endomorphism field. -/
def nativeMu (x y : Fin 3 → ℝ) : Space → ℂ :=
  BeltramiEnergy.selected MeasurableFrame.canonicalCover
    (T3QuadraticDictionary.mu G (T3NativeWPUnits.normalizedDirection G x y))

theorem nativeMu_field (x y : Fin 3 → ℝ) : nativeMu G x y=
    BeltramiEnergy.selected MeasurableFrame.canonicalCover
      (WPNativeBeltramiField.coefficients
        (T3QuadraticDictionary.field G (T3NativeWPUnits.normalizedDirection G x y)).val) := by
  exact (congrArg (BeltramiEnergy.selected MeasurableFrame.canonicalCover)
    (T3QuadraticDictionary.field_coefficients G (T3NativeWPUnits.normalizedDirection G x y))).symm

/-- ONE full-H1 map and actual weak-gradient mixed forms for EVERY native direction. -/
theorem native_mixed_admission : letI := gR;
    ∃ D : H0 →ₗ[ℝ] (Space → ℂ),∃ hD : ∀ u,MemLp (D u) 2 mu0,
      (∀ u,D u =ᵐ[mu0] RAW (GRAD u)) ∧
      (∀ u v,NonlinearForm.integralForm mu0 D hD u v=D0 u v) ∧
      (∀ (f : Space → ℝ) (hf : ContMDiff C 𝓘(ℝ,ℝ) ∞ f),
        D (T3AxialBaseline.liftSmooth G A f hf) =ᵐ[mu0]
          RAW (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient f)) ∧
      (∀ (x : Fin 3 → ℝ) (i : Fin 3),D (T3JointNativeForms.nativeCorrector G A x i) =ᵐ[mu0]
        RAW (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient
          (T3JointNativeForms.nativeCorrectorValue G x i))) ∧
      ∀ (x y : Fin 3 → ℝ) (k : ℝ) (hk : 0≤k)
        (hmu : AEStronglyMeasurable (nativeMu G x y) mu0)
        (hm : ∀ᵐ p ∂mu0,‖nativeMu G x y p‖≤k) (u v : H0),
        Integrable (fun p => (nativeMu G x y p*RAW (GRAD u) p*RAW (GRAD v) p).re) mu0 ∧
        Integrable (fun p => ‖nativeMu G x y p‖^2*
          (RAW (GRAD u) p*conj (RAW (GRAD v) p)).re) mu0 ∧
        Integrable (fun p => ‖nativeMu G x y p‖^2*
          (nativeMu G x y p*RAW (GRAD u) p*RAW (GRAD v) p).re) mu0 ∧
        GradientForm.l2Form mu0 D hD (nativeMu G x y) k hmu hm u v=
          -8*∫ p,(nativeMu G x y p*RAW (GRAD u) p*RAW (GRAD v) p).re ∂mu0 ∧
        HigherEnergy.quadratic mu0 D hD (nativeMu G x y) k hk hmu hm u v=
          8*∫ p,‖nativeMu G x y p‖^2*(RAW (GRAD u) p*conj (RAW (GRAD v) p)).re ∂mu0 ∧
        HigherEnergy.cubic mu0 D hD (nativeMu G x y) k hk hmu hm u v=
          -8*∫ p,‖nativeMu G x y p‖^2*
            (nativeMu G x y p*RAW (GRAD u) p*RAW (GRAD v) p).re ∂mu0 := by
  letI := gR
  letI : NormedAddCommGroup H0 := NG
  letI : NormedSpace ℝ H0 := NS
  letI : InnerProductSpace ℝ H0 := IP
  obtain ⟨D,hD,hAE,he,hform,hbound,hpair,hSmooth,hCorrector⟩ := admission G A
  refine ⟨D,hD,hAE,hform,hSmooth,hCorrector,?_⟩
  intro x y k hk hmu hm u v
  have hp := products_integrable mu0 D hD (nativeMu G x y) k hk hmu hm u v
  have h1 : (fun p => (nativeMu G x y p*D u p*D v p).re) =ᵐ[mu0]
      (fun p => (nativeMu G x y p*RAW (GRAD u) p*RAW (GRAD v) p).re) := by
    filter_upwards [hAE u,hAE v] with p hu hv
    rw [hu,hv]
  have h2 : (fun p => ‖nativeMu G x y p‖^2*(D u p*conj (D v p)).re) =ᵐ[mu0]
      (fun p => ‖nativeMu G x y p‖^2*(RAW (GRAD u) p*conj (RAW (GRAD v) p)).re) := by
    filter_upwards [hAE u,hAE v] with p hu hv
    rw [hu,hv]
  have h3 : (fun p => ‖nativeMu G x y p‖^2*(nativeMu G x y p*D u p*D v p).re) =ᵐ[mu0]
      (fun p => ‖nativeMu G x y p‖^2*
        (nativeMu G x y p*RAW (GRAD u) p*RAW (GRAD v) p).re) := by
    filter_upwards [hAE u,hAE v] with p hu hv
    rw [hu,hv]
  refine ⟨hp.1.congr h1,hp.2.1.congr h2,hp.2.2.congr h3,?_,?_,?_⟩
  · rw [Q1_apply,integral_congr_ae h1]
  · rw [Q2_apply,integral_congr_ae h2]
  · rw [Q3_apply,integral_congr_ae h3]

end Bolza.T3NativeFullEnergy

run_cmd do
  for n in [
    ``Bolza.T3NativeFullEnergy.weighted_pairing,
    ``Bolza.T3NativeFullEnergy.Q1_apply,
    ``Bolza.T3NativeFullEnergy.Q2_apply,
    ``Bolza.T3NativeFullEnergy.Q3_apply,
    ``Bolza.T3NativeFullEnergy.products_integrable,
    ``Bolza.T3NativeFullEnergy.admission,
    ``Bolza.T3NativeFullEnergy.nativeMu,
    ``Bolza.T3NativeFullEnergy.nativeMu_field,
    ``Bolza.T3NativeFullEnergy.native_mixed_admission] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

set_option pp.proofs true in
#print Bolza.T3NativeFullEnergy.weighted_pairing
#print axioms Bolza.T3NativeFullEnergy.weighted_pairing

set_option pp.proofs true in
#print Bolza.T3NativeFullEnergy.Q1_apply
#print axioms Bolza.T3NativeFullEnergy.Q1_apply

set_option pp.proofs true in
#print Bolza.T3NativeFullEnergy.Q2_apply
#print axioms Bolza.T3NativeFullEnergy.Q2_apply

set_option pp.proofs true in
#print Bolza.T3NativeFullEnergy.Q3_apply
#print axioms Bolza.T3NativeFullEnergy.Q3_apply

set_option pp.proofs true in
#print Bolza.T3NativeFullEnergy.products_integrable
#print axioms Bolza.T3NativeFullEnergy.products_integrable

set_option pp.proofs true in
#print Bolza.T3NativeFullEnergy.admission
#print axioms Bolza.T3NativeFullEnergy.admission

set_option pp.proofs true in
#print Bolza.T3NativeFullEnergy.nativeMu
#print axioms Bolza.T3NativeFullEnergy.nativeMu

set_option pp.proofs true in
#print Bolza.T3NativeFullEnergy.nativeMu_field
#print axioms Bolza.T3NativeFullEnergy.nativeMu_field

set_option pp.proofs true in
#print Bolza.T3NativeFullEnergy.native_mixed_admission
#print axioms Bolza.T3NativeFullEnergy.native_mixed_admission
