/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.T3NativeWPGenerators
public import Bolza.T3NativeScalarFrame

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
namespace Bolza.T3NativeWPDensity
open Complex Set Topology Filter Bundle MeasureTheory
open scoped ContDiff Manifold ComplexConjugate UpperHalfPlane ENNReal
open GluedCurve CurveAtlas GeneratorTransport WPNativeBolzaEvaluation
local notation "C" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

/-- The native analytic lift gives the same generator its real analytic map. -/
theorem real_analytic (G : Geometry) (g : Generator) :
    ContMDiff C C ω g.homeomorph := by
  have hf : ContMDiff P P ω g.homeomorph :=
    (ThinPartHolomorphicSource.realDiffeomorph G.projection
      (T3NativeWPCover.covering G) (T3NativeWPCover.surjective G)
      (T3NativeWPCover.complex_localDiffeo G) G.localDiffeo
      (T3NativeWPGenerators.complexDiffeomorph g)).contMDiff
  exact ThinPartRealModel.identity_to_complex.comp
    (hf.comp ThinPartRealModel.identity_to_real)

/-- Differentiate the actual identity-model commuting square. -/
theorem tangent_square (G : Geometry) (g : Generator) (p : Space)
    (v : TangentSpace P p) :
    LocalMaximalityModelMetric.tangentEquiv (g.homeomorph p)
      (mfderiv P P g.homeomorph p v)=
    mfderiv C C g.homeomorph p (LocalMaximalityModelMetric.tangentEquiv p v) := by
  have hf : ContMDiff P P ω g.homeomorph :=
    (ThinPartHolomorphicSource.realDiffeomorph G.projection
      (T3NativeWPCover.covering G) (T3NativeWPCover.surjective G)
      (T3NativeWPCover.complex_localDiffeo G) G.localDiffeo
      (T3NativeWPGenerators.complexDiffeomorph g)).contMDiff
  have hr := hf.mdifferentiable (by simp)
  have hc := (real_analytic G g).mdifferentiable (by simp)
  have hi : MDifferentiable P C (fun p : Space => p) :=
    (ThinPartRealModel.identity_to_complex (M:=Space)).mdifferentiable (by simp)
  change (LocalMaximalityModelMetric.tangentEquiv (g.homeomorph p)).toContinuousLinearMap
      (mfderiv P P g.homeomorph p v)=
    mfderiv C C g.homeomorph p ((LocalMaximalityModelMetric.tangentEquiv p).toContinuousLinearMap v)
  rw [LocalMaximalityModelMetric.tangentEquiv_coe,
    LocalMaximalityModelMetric.tangentEquiv_coe]
  calc
    _=mfderiv P C g.homeomorph p v :=
      (congrArg (fun L => L v) (mfderiv_comp p (hi (g.homeomorph p)) (hr p))).symm
    _=_ := congrArg (fun L => L v) (mfderiv_comp p (hc p) (hi p))

/-- The same actual metric is preserved on its original real-complex fibers. -/
theorem metric (G : Geometry) (g : Generator) (p : Space)
    (v w : TangentSpace C p) :
    G.metric.g.inner (g.homeomorph p) (mfderiv C C g.homeomorph p v)
      (mfderiv C C g.homeomorph p w)=G.metric.g.inner p v w := by
  letI := LocalMaximalityModelMetric.bundle (gC:=G.metric)
  have h := T3NativeWPGenerators.metric G g p
    ((LocalMaximalityModelMetric.tangentEquiv p).symm v)
    ((LocalMaximalityModelMetric.tangentEquiv p).symm w)
  simpa only [LocalMaximalityModelMetric.inner_eq (gC:=G.metric),
    tangent_square G g,ContinuousLinearEquiv.apply_symm_apply] using h

/-- The real derivative of the actual chart expression retains its complex unit derivative. -/
theorem coordinate_derivative (G : Geometry) (g : Generator)
    (i j : Bool) (k l : Kind) (p : Space) (hp : p∈(chart i k).source)
    (ht : g.homeomorph p∈(chart (g.targetSide i j) l).source)
    (hw : chart i k p∈g.domain i j k l) :
    LocalConformalFrame.coordinates (g.targetSide i j) l (g.homeomorph p) ht
      (mfderiv C C g.homeomorph p ((LocalConformalFrame.coordinates i k p hp).symm 1))=
      deriv (g.coordinate i j k l) (chart i k p) := by
  have hs := mdifferentiable_of_mem_atlas (I:=C) (chart_mem i k)
  have ht' := mdifferentiable_of_mem_atlas (I:=C) (chart_mem (g.targetSide i j) l)
  have hf := (real_analytic G g).mdifferentiable (by simp)
  have h := mfderiv_comp_apply_of_eq (chart i k p)
    ((ht'.mdifferentiableAt ht).comp p (hf p))
    (hs.mdifferentiableAt_symm ((chart i k).map_source hp))
    ((chart i k).left_inv hp) (1:ℂ)
  rw [mfderiv_eq_fderiv,mfderiv_comp p (ht'.mdifferentiableAt ht) (hf p)] at h
  change fderiv ℝ (fun z => chart (g.targetSide i j) l
      (g.homeomorph ((chart i k).symm z))) (chart i k p) 1=
    LocalConformalFrame.coordinates (g.targetSide i j) l (g.homeomorph p) ht
      (mfderiv C C g.homeomorph p ((LocalConformalFrame.coordinates i k p hp).symm 1)) at h
  have he : (fun z => chart (g.targetSide i j) l (g.homeomorph ((chart i k).symm z)))=
      g.coordinate i j k l := by cases g <;> rfl
  rw [he] at h
  have ha := ((T3NativeWPGenerators.coordinate_analytic g i j k l) _ hw).contDiffAt
    ((T3NativeWPGenerators.domain_open g i j k l).mem_nhds hw)
  have hd := (ha.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hu : fderiv ℝ (g.coordinate i j k l) (chart i k p) 1=
      deriv (g.coordinate i j k l) (chart i k p) := by
    simpa using congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) hd.fderiv
  exact h.symm.trans hu

/-- Evaluate the actual isometry on a chart coordinate unit, without metric normalization. -/
theorem density_in_chart (G : Geometry) (g : Generator)
    (i j : Bool) (k l : Kind) (p : Space) (hp : p∈(chart i k).source)
    (ht : g.homeomorph p∈(chart (g.targetSide i j) l).source)
    (hw : chart i k p∈g.domain i j k l) :
    G.rho i k ⟨p,hp⟩=G.rho (g.targetSide i j) l ⟨g.homeomorph p,ht⟩*
      ‖deriv (g.coordinate i j k l) (chart i k p)‖^2 := by
  have h := metric G g p ((LocalConformalFrame.coordinates i k p hp).symm 1)
    ((LocalConformalFrame.coordinates i k p hp).symm 1)
  simp only [T3NativeScalarFrame.metric_in_chart G (g.targetSide i j) l (g.homeomorph p) ht,
    T3NativeScalarFrame.metric_in_chart G i k p hp,LocalConformalFrame.metric_apply,
    coordinate_derivative G g i j k l p hp ht hw,ContinuousLinearEquiv.apply_symm_apply,
    real_inner_self_eq_norm_sq,norm_one,one_pow,mul_one] at h
  simpa only [T3NativeScalarFrame.density] using h.symm

/-- The exact pre-existing source-coordinate density law is derived for SAME G. -/
theorem density_invariant (G : Geometry) (g : Generator) : g.DensityInvariant G.rho := by
  intro i j k l w hw
  let p := QuadraticGram.parameterPoint i k w (g.source_target i j k l w hw).1
  have hc : chart i k p.val=w := (chart i k).right_inv (by
    rw [chart_target]; exact (g.source_target i j k l w hw).1)
  have ht : g.homeomorph p.val∈(chart (g.targetSide i j) l).source :=
    T3NativeWPGenerators.target_source g i j k l w hw
  have hd : chart i k p.val∈g.domain i j k l := by rw [hc]; exact hw
  have h := density_in_chart G g i j k l p.val p.property ht hd
  rw [hc] at h
  have he : (⟨g.homeomorph p.val,ht⟩ : FrameRegularity.Patch (g.targetSide i j) l)=
      QuadraticGram.parameterPoint (g.targetSide i j) l (g.coordinate i j k l w)
        (g.source_target i j k l w hw).2.1 :=
    Subtype.ext (g.source_target i j k l w hw).2.2.symm
  rw [he] at h
  exact h

end Bolza.T3NativeWPDensity

run_cmd do
  for n in [
    ``Bolza.T3NativeWPDensity.real_analytic,
    ``Bolza.T3NativeWPDensity.tangent_square,
    ``Bolza.T3NativeWPDensity.metric,
    ``Bolza.T3NativeWPDensity.coordinate_derivative,
    ``Bolza.T3NativeWPDensity.density_in_chart,
    ``Bolza.T3NativeWPDensity.density_invariant] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

set_option pp.proofs true in
#print Bolza.T3NativeWPDensity.real_analytic
#print axioms Bolza.T3NativeWPDensity.real_analytic
set_option pp.proofs true in
#print Bolza.T3NativeWPDensity.tangent_square
#print axioms Bolza.T3NativeWPDensity.tangent_square
set_option pp.proofs true in
#print Bolza.T3NativeWPDensity.metric
#print axioms Bolza.T3NativeWPDensity.metric
set_option pp.proofs true in
#print Bolza.T3NativeWPDensity.coordinate_derivative
#print axioms Bolza.T3NativeWPDensity.coordinate_derivative
set_option pp.proofs true in
#print Bolza.T3NativeWPDensity.density_in_chart
#print axioms Bolza.T3NativeWPDensity.density_in_chart
set_option pp.proofs true in
#print Bolza.T3NativeWPDensity.density_invariant
#print axioms Bolza.T3NativeWPDensity.density_invariant
