/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.T3ScalarChartFrame
public import Bolza.T3AxialBaseline

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
namespace Bolza.T3NativeScalarFrame
open Complex Set Topology Filter Bundle MeasureTheory
open scoped ContDiff Manifold UpperHalfPlane ENNReal
open GluedCurve CurveAtlas WPNativeBolzaEvaluation
local notation "Ic" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)

variable (G : Geometry) (i : Bool) (k : Kind) (p : Space)
    (hp : p∈(chart i k).source)

/-- The density is taken from the SAME supplied Geometry, not a new metric. -/
def density : ℝ := G.rho i k ⟨p,hp⟩
def coefficient (f : Space → ℝ) : ℂ :=
  T3ScalarChartFrame.coefficient f i k p hp (density G i k p hp)
def localGradient (f : Space → ℝ) : TangentSpace Ic p :=
  T3ScalarChartFrame.gradient f i k p hp (density G i k p hp)

theorem metric_in_chart (v w : TangentSpace Ic p) :
    G.metric.g.inner p v w=LocalConformalFrame.metric i k p hp (density G i k p hp) v w := by
  rw [G.assembled,FrameChange.assembledMetric_in_chart _ _ G.compatible i k p hp]
  rfl

theorem frame_orthonormal (j l : Fin 2) :
    G.metric.g.inner p
      (LocalConformalFrame.frame i k p hp (density G i k p hp) j)
      (LocalConformalFrame.frame i k p hp (density G i k p hp) l)=if j=l then 1 else 0 := by
  rw [metric_in_chart]
  exact LocalConformalFrame.orthonormal i k p hp _ (G.positive i k ⟨p,hp⟩) j l

theorem coefficient_formula (f : Space → ℝ) (hf : MDifferentiable Ic IR f) :
    coefficient G i k p hp f=
      T3ScalarChartFrame.coordinateCoefficient f i k p/(Real.sqrt (density G i k p hp) : ℂ) :=
  T3ScalarChartFrame.coefficient_formula f i k p hp hf _

/-- A genuine local equality of functions is needed to identify derivatives.
No pointwise sample or Jet correctness hypothesis is used. -/
theorem coefficient_of_germ (f : Space → ℝ) (hf : MDifferentiable Ic IR f)
    (F : ThinPartFermi.Plane → ℝ)
    (hF : DifferentiableAt ℝ F (ThinPartRealModel.coordinates (chart i k p)))
    (hg : T3ScalarChartFrame.chartFunction f i k =ᶠ[𝓝 (chart i k p)]
      (fun z => F (ThinPartRealModel.coordinates z))) :
    coefficient G i k p hp f=
      T3ChamberDifferential.dz F (ThinPartRealModel.coordinates (chart i k p))/
        (Real.sqrt (density G i k p hp) : ℂ) := by
  rw [coefficient_formula G i k p hp f hf]
  unfold T3ScalarChartFrame.coordinateCoefficient
  rw [hg.fderiv_eq]
  rw [T3ScalarChartFrame.plane_coefficient F _ hF]

theorem localGradient_pair (f : Space → ℝ) (hf : MDifferentiable Ic IR f)
    (v : TangentSpace Ic p) :
    G.metric.g.inner p (localGradient G i k p hp f) v=T3ScalarChartFrame.differential f p v := by
  rw [metric_in_chart]
  exact T3ScalarChartFrame.gradient_pairing f i k p hp hf _ (G.positive i k ⟨p,hp⟩) v

theorem localGradient_mixed (f h : Space → ℝ) (hf : MDifferentiable Ic IR f)
    (hh : MDifferentiable Ic IR h) :
    G.metric.g.inner p (localGradient G i k p hp f) (localGradient G i k p hp h)=
      4*(coefficient G i k p hp f*star (coefficient G i k p hp h)).re := by
  rw [metric_in_chart]
  exact T3ScalarChartFrame.mixed_gradient f i k p hp h hf hh _ (G.positive i k ⟨p,hp⟩)

section Source
attribute [local instance] T3AxialBaseline.sourcePseudoMetric T3AxialBaseline.sourceCharts
  T3AxialBaseline.sourceManifold
local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "mu0" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient

/-- Pointwise uniqueness identifies the already defined native gradient. -/
theorem native_gradient (f : Space → ℝ) (hf : ContMDiff Ic IR ∞ f) :
    letI := gR
    ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient f p=
      (LocalMaximalityModelMetric.tangentEquiv p).symm (localGradient G i k p hp f) := by
  letI := gR
  apply ext_inner_right ℝ (E := TangentSpace P p)
  intro v
  calc
    _ = (NormedSpace.fromTangentSpace (f p)) (mfderiv P IR f p v) :=
      ThinPartSourceSmooth.gradient_pair G.group G.disjoint G.projection G.quotient
        G.projection_eq G.localDiffeo HG f (ThinPartRealModel.scalar_smooth f hf) p v
    _ = _ := (LocalMaximalityModelMetric.gradient_pair (gC:=G.metric) f
      (hf.mdifferentiable (by simp)) p (localGradient G i k p hp f)
      (localGradient_pair G i k p hp f (hf.mdifferentiable (by simp))) v).symm

theorem native_mixed (f h : Space → ℝ) (hf : ContMDiff Ic IR ∞ f)
    (hh : ContMDiff Ic IR ∞ h) :
    letI := gR
    @inner ℝ (TangentSpace P p) _
      (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient f p)
      (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient h p)=
      4*(coefficient G i k p hp f*star (coefficient G i k p hp h)).re := by
  letI := gR
  rw [native_gradient G i k p hp f hf,native_gradient G i k p hp h hh,
    LocalMaximalityModelMetric.gradient_energy (gC:=G.metric)]
  exact localGradient_mixed G i k p hp f h (hf.mdifferentiable (by simp)) (hh.mdifferentiable (by simp))

/-- The full H1 gradient agrees AE with that SAME native covector formula. -/
theorem h1_gradient_ae (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (f : Space → ℝ) (hf : ContMDiff Ic IR ∞ f) :
    letI := gR
    ∀ᵐ q ∂mu0, ∀ hq : q∈(chart i k).source,
      ThinPartSourceH1.gradient G.group G.disjoint G.projection G.quotient
        G.projection_eq G.localDiffeo HG A (T3AxialBaseline.liftSmooth G A f hf) q=
      (LocalMaximalityModelMetric.tangentEquiv q).symm (localGradient G i k q hq f) := by
  letI := gR
  filter_upwards [T3AxialBaseline.liftSmooth_gradient G A f hf] with q hq
  intro hs
  rw [hq,native_gradient G i k q hs f hf]

end Source
end Bolza.T3NativeScalarFrame

run_cmd do
  for n in [
    ``Bolza.T3NativeScalarFrame.density,
    ``Bolza.T3NativeScalarFrame.coefficient,
    ``Bolza.T3NativeScalarFrame.localGradient,
    ``Bolza.T3NativeScalarFrame.metric_in_chart,
    ``Bolza.T3NativeScalarFrame.frame_orthonormal,
    ``Bolza.T3NativeScalarFrame.coefficient_formula,
    ``Bolza.T3NativeScalarFrame.coefficient_of_germ,
    ``Bolza.T3NativeScalarFrame.localGradient_pair,
    ``Bolza.T3NativeScalarFrame.localGradient_mixed,
    ``Bolza.T3NativeScalarFrame.native_gradient,
    ``Bolza.T3NativeScalarFrame.native_mixed,
    ``Bolza.T3NativeScalarFrame.h1_gradient_ae] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print Bolza.T3NativeScalarFrame.density
#print axioms Bolza.T3NativeScalarFrame.density
#print Bolza.T3NativeScalarFrame.coefficient
#print axioms Bolza.T3NativeScalarFrame.coefficient
#print Bolza.T3NativeScalarFrame.localGradient
#print axioms Bolza.T3NativeScalarFrame.localGradient
#print Bolza.T3NativeScalarFrame.metric_in_chart
#print axioms Bolza.T3NativeScalarFrame.metric_in_chart
#print Bolza.T3NativeScalarFrame.frame_orthonormal
#print axioms Bolza.T3NativeScalarFrame.frame_orthonormal
#print Bolza.T3NativeScalarFrame.coefficient_formula
#print axioms Bolza.T3NativeScalarFrame.coefficient_formula
#print Bolza.T3NativeScalarFrame.coefficient_of_germ
#print axioms Bolza.T3NativeScalarFrame.coefficient_of_germ
#print Bolza.T3NativeScalarFrame.localGradient_pair
#print axioms Bolza.T3NativeScalarFrame.localGradient_pair
#print Bolza.T3NativeScalarFrame.localGradient_mixed
#print axioms Bolza.T3NativeScalarFrame.localGradient_mixed
#print Bolza.T3NativeScalarFrame.native_gradient
#print axioms Bolza.T3NativeScalarFrame.native_gradient
#print Bolza.T3NativeScalarFrame.native_mixed
#print axioms Bolza.T3NativeScalarFrame.native_mixed
#print Bolza.T3NativeScalarFrame.h1_gradient_ae
#print axioms Bolza.T3NativeScalarFrame.h1_gradient_ae
