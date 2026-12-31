/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeBolzaEvaluation
public import Bolza.EquivariantEnergy
public import Bolza.LocalMaximalitySourceSmoothH1
public import Bolza.ThinPartVertexNamedTrial
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
namespace Bolza.T3AxialBaseline
open Complex Set Topology Filter Bundle MeasureTheory
open scoped ContDiff Manifold UpperHalfPlane ENNReal
open GluedCurve CurveAtlas WPNativeBolzaEvaluation
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)

-- T02: exact binary64 dyadics from the independently pinned variation table.
def variationCoef : Fin 8 → ℝ := ![-3522408333574795/2251799813685248,4194089364572395/4503599627370496,1551320627853487/4503599627370496,-586167424681907/2251799813685248,5432812047373155/9007199254740992,-831984498317379/4503599627370496,-4124876650439183/18014398509481984,1087414494080305/36028797018963968]
def variationA : Fin 8 → ℕ := ![0,0,0,0,1,1,1,1]
def variationB : Fin 8 → ℕ := ![0,0,0,0,0,0,0,0]
def variationC : Fin 8 → Fin 2 := ![0,1,0,1,0,1,0,1]
def variationD : Fin 8 → Fin 2 := ![0,0,1,1,0,0,1,1]

/-- T01 reuses the accepted sixteen-row Temple table literally. -/
def coneRaw (p : Space) : Octahedral.Triple :=
  EquivariantTrial.trial Finset.univ ThinPartVertexNamedTrial.realCoef
    ThinPartVertexNamedTrial.a ThinPartVertexNamedTrial.b
    ThinPartVertexNamedTrial.c ThinPartVertexNamedTrial.d p

/-- T02 is a distinct eight-row variation triple in the same Z,X,Y order. -/
def baseRaw (p : Space) : Octahedral.Triple :=
  EquivariantTrial.trial Finset.univ variationCoef variationA variationB variationC variationD p

/-- Exact real normalization parameter; no midpoint or unit-Gram claim is supplied.
In the source specialization m is the corresponding exact sphere component mass. -/
def normalized (raw : Space → Octahedral.Triple) (m : ℝ) (i : Fin 3) (p : Space) : ℝ :=
  raw p i / Real.sqrt (2*m)

def coneValue (m5 : ℝ) (i : Fin 3) : Space → ℝ := normalized coneRaw m5 i
def baseValue (m : ℝ) (i : Fin 3) : Space → ℝ := normalized baseRaw m i

variable {J : Type*} (s : Finset J) (coef : J → ℝ)
    (a b : J → ℕ) (c d : J → Fin 2)

theorem axial_smooth (i : Fin 3) :
    ContMDiff Ir IR ∞ (fun p => EquivariantTrial.trial s coef a b c d p i) := by
  have he : EquivariantEnergy.values s coef a b c d (EquivariantEnergy.column i) =
      (fun p => EquivariantTrial.trial s coef a b c d p i) :=
    funext (EquivariantEnergy.column_value s coef a b c d i)
  rw [← he]
  exact (EquivariantEnergy.smooth_values s coef a b c d (EquivariantEnergy.column i)).of_le (by simp)

theorem cone_smooth (m5 : ℝ) (i : Fin 3) : ContMDiff Ir IR ∞ (coneValue m5 i) := by
  exact (axial_smooth Finset.univ ThinPartVertexNamedTrial.realCoef
    ThinPartVertexNamedTrial.a ThinPartVertexNamedTrial.b
    ThinPartVertexNamedTrial.c ThinPartVertexNamedTrial.d i).div_const _

theorem base_smooth (m : ℝ) (i : Fin 3) : ContMDiff Ir IR ∞ (baseValue m i) := by
  exact (axial_smooth Finset.univ variationCoef variationA variationB variationC variationD i).div_const _

/-- Both actual affine copies have the existing literal Z,X,Y coordinate law. -/
theorem axial_affine (i : Bool) (p : Affine) :
    EquivariantTrial.trial s coef a b c d (inclusion i p) =
      fun n => ∑ j ∈ s,coef j * EquivariantTrial.basis (a j) (b j) (c j) (d j)
        (VectorTrial.localCoordinates i p.val.1) n := by
  unfold EquivariantTrial.trial
  rw [VectorTrial.coordinates_restriction]

section Source
variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
@[instance_reducible]
def sourcePseudoMetric : PseudoEMetricSpace Space := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  infer_instance
attribute [local instance] sourcePseudoMetric
@[instance_reducible]
def sourceCharts : ChartedSpace ThinPartFermi.Plane Space := ThinPartRealModel.chartedSpace Space
attribute [local instance] sourceCharts
@[instance_reducible]
def sourceManifold : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
attribute [local instance] sourceManifold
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

/-- Actual smooth pullback construction in the full compact-test H1 graph. -/
def liftSmooth (f : Space → ℝ) (hf : ContMDiff Ir IR ∞ f) :
    letI := gR
    H0 := by
  letI := gR
  exact (ThinPartSourceH1.h1Equiv G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A).symm
    (ThinPartAmbientSmoothScalar.smoothH1 G.group G.disjoint
      (ThinPartIsometryAnalytic.groups_analytic G.group) A (f ∘ G.quotient)
      (ThinPartSourceSmooth.pull_smooth G.group G.disjoint G.projection G.quotient
        G.projection_eq G.localDiffeo f (ThinPartRealModel.scalar_smooth f hf))
      (ThinPartSourceSmooth.pull_compact G.group G.disjoint G.quotient f))

theorem liftSmooth_ae (f : Space → ℝ) (hf : ContMDiff Ir IR ∞ f) :
    letI := gR
    ∀ᵐ p ∂mu0,VAL (liftSmooth G A f hf) p = f p := by
  letI := gR
  exact ThinPartSourceSmooth.value_ae G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG f (ThinPartRealModel.scalar_smooth f hf)

/-- These are baseline H1 elements, not assumed physical eigenspace trials. -/
def cone (m5 : ℝ) :
    letI := gR
    Fin 3 → H0 := by
  letI := gR
  exact fun i => liftSmooth G A (coneValue m5 i) (cone_smooth m5 i)
def base (m : ℝ) :
    letI := gR
    Fin 3 → H0 := by
  letI := gR
  exact fun i => liftSmooth G A (baseValue m i) (base_smooth m i)

theorem cone_ae (m5 : ℝ) (i : Fin 3) :
    letI := gR
    ∀ᵐ p ∂mu0,VAL (cone G A m5 i) p = coneRaw p i / Real.sqrt (2*m5) := by
  letI := gR
  exact liftSmooth_ae G A (coneValue m5 i) (cone_smooth m5 i)

theorem base_ae (m : ℝ) (i : Fin 3) :
    letI := gR
    ∀ᵐ p ∂mu0,VAL (base G A m i) p = baseRaw p i / Real.sqrt (2*m) := by
  letI := gR
  exact liftSmooth_ae G A (baseValue m i) (base_smooth m i)

/-- The selected graph gradient satisfies ALL original compact C1 tests. -/
theorem liftSmooth_weak (f : Space → ℝ) (hf : ContMDiff Ir IR ∞ f) :
    letI := gR
    ThinPartSourceH1.IsWeakGradient G.group G.disjoint G.projection G.quotient
      (VAL (liftSmooth G A f hf)) (GRAD (liftSmooth G A f hf)) := by
  letI := gR
  exact ThinPartSourceH1.gradient_spec G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A (liftSmooth G A f hf)

/-- The selected weak gradient equals the actual native smooth differential gradient AE. -/
theorem liftSmooth_gradient (f : Space → ℝ) (hf : ContMDiff Ir IR ∞ f) :
    letI := gR
    ∀ᵐ p ∂mu0,GRAD (liftSmooth G A f hf) p =
      ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient f p := by
  letI := gR
  have hn := ThinPartAmbientSmoothScalar.smoothH1_gradient G.group G.disjoint
    (ThinPartIsometryAnalytic.groups_analytic G.group) A (f ∘ G.quotient)
    (ThinPartSourceSmooth.pull_smooth G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo f (ThinPartRealModel.scalar_smooth f hf))
    (ThinPartSourceSmooth.pull_compact G.group G.disjoint G.quotient f)
  have hh := (ThinPartSourceVolume.inverse_measurePreserving G.group G.disjoint
    G.projection G.quotient G.projection_eq G.localDiffeo HG).quasiMeasurePreserving.ae hn
  filter_upwards [hh] with p hp
  unfold ThinPartSourceH1.gradient liftSmooth
  rw [LinearEquiv.apply_symm_apply]
  unfold ThinPartSourceSmooth.gradient ThinPartSourceTests.pushforward VectorField.mpullback
  rw [hp]

/-- Literal mixed masses for arbitrary smooth admitted values in the SAME source measure. -/
theorem liftSmooth_mass (f g : Space → ℝ) (hf : ContMDiff Ir IR ∞ f)
    (hg : ContMDiff Ir IR ∞ g) :
    letI := gR
    (∫ p,VAL (liftSmooth G A f hf) p * VAL (liftSmooth G A g hg) p ∂mu0) =
      ∫ p,f p*g p ∂mu0 := by
  letI := gR
  apply integral_congr_ae
  filter_upwards [liftSmooth_ae G A f hf,liftSmooth_ae G A g hg] with p hp hq
  rw [hp,hq]


include A in
/-- Mixed raw masses are integrable, so the integral equality is not totalization. -/
theorem liftSmooth_mass_integrable (f g : Space → ℝ) (hf : ContMDiff Ir IR ∞ f)
    (hg : ContMDiff Ir IR ∞ g) :
    letI := gR
    Integrable (fun p => f p*g p) mu0 := by
  letI := gR
  have hi := (Lp.memLp (VAL (liftSmooth G A f hf))).integrable_mul
    (Lp.memLp (VAL (liftSmooth G A g hg)))
  apply hi.congr
  filter_upwards [liftSmooth_ae G A f hf,liftSmooth_ae G A g hg] with p hp hq
  change VAL (liftSmooth G A f hf) p * VAL (liftSmooth G A g hg) p = f p*g p
  rw [hp,hq]

/-- Mixed graph Dirichlet forms use the literal actual smooth gradient pair. -/
theorem liftSmooth_dirichlet (f g : Space → ℝ) (hf : ContMDiff Ir IR ∞ f)
    (hg : ContMDiff Ir IR ∞ g) :
    letI := gR
    ThinPartSourceOperator.dirichlet G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A (liftSmooth G A f hf) (liftSmooth G A g hg) =
      ∫ p,@inner ℝ (TangentSpace P p) _
        (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient f p)
        (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient g p) ∂mu0 := by
  letI := gR
  unfold ThinPartSourceOperator.dirichlet
  apply integral_congr_ae
  filter_upwards [liftSmooth_gradient G A f hf,liftSmooth_gradient G A g hg] with p hp hq
  rw [hp,hq]

include A in
/-- The literal mixed gradient integral is genuinely integrable. -/
theorem liftSmooth_dirichlet_integrable (f g : Space → ℝ) (hf : ContMDiff Ir IR ∞ f)
    (hg : ContMDiff Ir IR ∞ g) :
    letI := gR
    Integrable (fun p => @inner ℝ (TangentSpace P p) _
      (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient f p)
      (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient g p)) mu0 := by
  letI := gR
  have hi := ThinPartSourceOperator.pairing_integrable G.group G.disjoint G.projection
    G.quotient G.projection_eq G.localDiffeo HG A (liftSmooth G A f hf) (liftSmooth G A g hg)
  apply hi.congr
  filter_upwards [liftSmooth_gradient G A f hf,liftSmooth_gradient G A g hg] with p hp hq
  rw [hp,hq]

end Source
end Bolza.T3AxialBaseline

run_cmd do
  for n in [
      ``Bolza.T3AxialBaseline.variationCoef,
      ``Bolza.T3AxialBaseline.variationA,
      ``Bolza.T3AxialBaseline.variationB,
      ``Bolza.T3AxialBaseline.variationC,
      ``Bolza.T3AxialBaseline.variationD,
      ``Bolza.T3AxialBaseline.coneRaw,
      ``Bolza.T3AxialBaseline.baseRaw,
      ``Bolza.T3AxialBaseline.normalized,
      ``Bolza.T3AxialBaseline.coneValue,
      ``Bolza.T3AxialBaseline.baseValue,
      ``Bolza.T3AxialBaseline.axial_smooth,
      ``Bolza.T3AxialBaseline.cone_smooth,
      ``Bolza.T3AxialBaseline.base_smooth,
      ``Bolza.T3AxialBaseline.axial_affine,
      ``Bolza.T3AxialBaseline.sourcePseudoMetric,
      ``Bolza.T3AxialBaseline.sourceCharts,
      ``Bolza.T3AxialBaseline.sourceManifold,
      ``Bolza.T3AxialBaseline.liftSmooth,
      ``Bolza.T3AxialBaseline.liftSmooth_ae,
      ``Bolza.T3AxialBaseline.cone,
      ``Bolza.T3AxialBaseline.base,
      ``Bolza.T3AxialBaseline.cone_ae,
      ``Bolza.T3AxialBaseline.base_ae,
      ``Bolza.T3AxialBaseline.liftSmooth_weak,
      ``Bolza.T3AxialBaseline.liftSmooth_gradient,
      ``Bolza.T3AxialBaseline.liftSmooth_mass,
      ``Bolza.T3AxialBaseline.liftSmooth_mass_integrable,
      ``Bolza.T3AxialBaseline.liftSmooth_dirichlet,
      ``Bolza.T3AxialBaseline.liftSmooth_dirichlet_integrable] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print Bolza.T3AxialBaseline.variationCoef
#print axioms Bolza.T3AxialBaseline.variationCoef
#print Bolza.T3AxialBaseline.variationA
#print axioms Bolza.T3AxialBaseline.variationA
#print Bolza.T3AxialBaseline.variationB
#print axioms Bolza.T3AxialBaseline.variationB
#print Bolza.T3AxialBaseline.variationC
#print axioms Bolza.T3AxialBaseline.variationC
#print Bolza.T3AxialBaseline.variationD
#print axioms Bolza.T3AxialBaseline.variationD
#print Bolza.T3AxialBaseline.coneRaw
#print axioms Bolza.T3AxialBaseline.coneRaw
#print Bolza.T3AxialBaseline.baseRaw
#print axioms Bolza.T3AxialBaseline.baseRaw
#print Bolza.T3AxialBaseline.normalized
#print axioms Bolza.T3AxialBaseline.normalized
#print Bolza.T3AxialBaseline.coneValue
#print axioms Bolza.T3AxialBaseline.coneValue
#print Bolza.T3AxialBaseline.baseValue
#print axioms Bolza.T3AxialBaseline.baseValue
#print Bolza.T3AxialBaseline.axial_smooth
#print axioms Bolza.T3AxialBaseline.axial_smooth
#print Bolza.T3AxialBaseline.cone_smooth
#print axioms Bolza.T3AxialBaseline.cone_smooth
#print Bolza.T3AxialBaseline.base_smooth
#print axioms Bolza.T3AxialBaseline.base_smooth
#print Bolza.T3AxialBaseline.axial_affine
#print axioms Bolza.T3AxialBaseline.axial_affine
#print Bolza.T3AxialBaseline.sourcePseudoMetric
#print axioms Bolza.T3AxialBaseline.sourcePseudoMetric
#print Bolza.T3AxialBaseline.sourceCharts
#print axioms Bolza.T3AxialBaseline.sourceCharts
#print Bolza.T3AxialBaseline.sourceManifold
#print axioms Bolza.T3AxialBaseline.sourceManifold
#print Bolza.T3AxialBaseline.liftSmooth
#print axioms Bolza.T3AxialBaseline.liftSmooth
#print Bolza.T3AxialBaseline.liftSmooth_ae
#print axioms Bolza.T3AxialBaseline.liftSmooth_ae
#print Bolza.T3AxialBaseline.cone
#print axioms Bolza.T3AxialBaseline.cone
#print Bolza.T3AxialBaseline.base
#print axioms Bolza.T3AxialBaseline.base
#print Bolza.T3AxialBaseline.cone_ae
#print axioms Bolza.T3AxialBaseline.cone_ae
#print Bolza.T3AxialBaseline.base_ae
#print axioms Bolza.T3AxialBaseline.base_ae
#print Bolza.T3AxialBaseline.liftSmooth_weak
#print axioms Bolza.T3AxialBaseline.liftSmooth_weak
#print Bolza.T3AxialBaseline.liftSmooth_gradient
#print axioms Bolza.T3AxialBaseline.liftSmooth_gradient
#print Bolza.T3AxialBaseline.liftSmooth_mass
#print axioms Bolza.T3AxialBaseline.liftSmooth_mass
#print Bolza.T3AxialBaseline.liftSmooth_mass_integrable
#print axioms Bolza.T3AxialBaseline.liftSmooth_mass_integrable
#print Bolza.T3AxialBaseline.liftSmooth_dirichlet
#print axioms Bolza.T3AxialBaseline.liftSmooth_dirichlet
#print Bolza.T3AxialBaseline.liftSmooth_dirichlet_integrable
#print axioms Bolza.T3AxialBaseline.liftSmooth_dirichlet_integrable
