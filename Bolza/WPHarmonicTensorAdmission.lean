/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPDiskNativeEvaluation
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Bolza.WPHarmonicTensorAdmission
open Complex Metric Set Topology Filter Bundle MeasureTheory
open scoped ContDiff Manifold ComplexConjugate UpperHalfPlane ENNReal
open GluedCurve CurveAtlas H0ComplexRegularBundle H0QuadraticSectionsPrepared
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)

theorem inverse_covariance (mu nu d : ℂ) (a r : ℝ)
    (hmu : nu=mu*(conj ((‖d‖:ℂ)/d))^2) (ha : a=r*‖d‖^2) :
    (r:ℂ)*conj nu*d^2=(a:ℂ)*conj mu := by
  by_cases hd : d=0
  · subst d
    simp_all
  · rw [hmu,ha]
    simp only [map_mul,map_pow,Complex.conj_conj,Complex.ofReal_mul,Complex.ofReal_pow]
    field_simp [hd]
    <;> ring

theorem normalized_inverse (mu : ℂ) (r : ℝ) (hr : r≠0) :
    conj ((r:ℂ)*conj mu)/(r:ℂ)=mu := by
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_conj]
  field_simp [show (r:ℂ)≠0 by exact_mod_cast hr]

theorem conjugate_scalar (mu a : ℂ) (r : ℝ) :
    (r:ℂ)*conj (a*mu)=conj a*((r:ℂ)*conj mu) := by
  rw [map_mul]
  ring

/-- The actual inverse chart on its genuine parameter subtype. -/
def parameterPoint (i : Bool) (k : Kind) (w : parameters k) : FrameRegularity.Patch i k :=
  ⟨(chart i k).symm w.val,(chart i k).map_target (by rw [chart_target];exact w.property)⟩

def localQuadratic (mu : ∀ i k,FrameRegularity.Patch i k → ℂ)
    (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
    (i : Bool) (k : Kind) (p : FrameRegularity.Patch i k) : ℂ :=
  (rho i k p:ℂ)*conj (mu i k p)

def parameterCoefficients (mu : ∀ i k,FrameRegularity.Patch i k → ℂ)
    (rho : ∀ i k,FrameRegularity.Patch i k → ℝ) : ∀ (i : Bool) (k : Kind),parameters k → ℂ :=
  fun i k w => localQuadratic mu rho i k (parameterPoint i k w)

/-- Independent harmonicity: genuine-domain holomorphy of rho*conjugate(mu), not an image. -/
def Harmonic (mu : ∀ i k,FrameRegularity.Patch i k → ℂ)
    (rho : ∀ i k,FrameRegularity.Patch i k → ℝ) : Prop :=
  ∀ i k,DifferentiableOn ℂ (extend (parameterCoefficients mu rho) i k) (parameters k)

variable (mu : ∀ i k,FrameRegularity.Patch i k → ℂ)
    (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)

theorem parameter_on_chart (i : Bool) (k : Kind) (p : Space)
    (hp : p∈(chart i k).source) :
    extend (parameterCoefficients mu rho) i k (chart i k p)=localQuadratic mu rho i k ⟨p,hp⟩ := by
  have ht := (chart i k).map_source hp
  rw [chart_target] at ht
  have hw : chart i k p∈parameters k := ht
  rw [H0QuadraticSectionsPrepared.extend,dif_pos hw]
  change localQuadratic mu rho i k (parameterPoint i k ⟨chart i k p,hw⟩)=_
  apply congrArg (localQuadratic mu rho i k)
  apply Subtype.ext
  exact (chart i k).left_inv hp

theorem local_covariance (hr : FrameChange.Compatible rho) (hc : BeltramiEnergy.Compatible mu)
    (i j : Bool) (k l : Kind) (p : Space)
    (hp : p∈(chart i k).source) (hq : p∈(chart j l).source) :
    localQuadratic mu rho j l ⟨p,hq⟩*(FrameChange.multiplier i j k l p)^2=
      localQuadratic mu rho i k ⟨p,hp⟩ := by
  apply inverse_covariance
  · simpa only [FrameChange.phase] using hc i j k l p hp hq
  · exact hr i j k l p hp hq

theorem parameter_covariance (hr : FrameChange.Compatible rho) (hc : BeltramiEnergy.Compatible mu)
    (i j : Bool) (k l : Kind) (w : ℂ)
    (hw : w∈((chart i k).symm.trans (chart j l)).source) :
    extend (parameterCoefficients mu rho) j l (FrameChange.transition i j k l w)*
      deriv (FrameChange.transition i j k l) w^2=extend (parameterCoefficients mu rho) i k w := by
  change w∈(chart i k).target ∧ (chart i k).symm w∈(chart j l).source at hw
  let p := (chart i k).symm w
  have hp : p∈(chart i k).source := (chart i k).map_target hw.1
  have hq : p∈(chart j l).source := hw.2
  have he : chart i k p=w := (chart i k).right_inv hw.1
  have ht : FrameChange.transition i j k l w=chart j l p := rfl
  have hi : extend (parameterCoefficients mu rho) i k w=localQuadratic mu rho i k ⟨p,hp⟩ := by
    rw [← he]
    exact parameter_on_chart mu rho i k p hp
  rw [ht,parameter_on_chart mu rho j l p hq,hi]
  have h := local_covariance mu rho hr hc i j k l p hp hq
  change localQuadratic mu rho j l ⟨p,hq⟩*deriv (FrameChange.transition i j k l) (chart i k p)^2=
    localQuadratic mu rho i k ⟨p,hp⟩ at h
  rw [he] at h
  exact h

/-- Construct the coefficient, holomorphy and covariance fields from the independent local family. -/
def quadraticSection (hr : FrameChange.Compatible rho) (hc : BeltramiEnergy.Compatible mu)
    (hh : Harmonic mu rho) : QuadraticSection where
  coefficients := parameterCoefficients mu rho
  holomorphic := hh
  covariance := parameter_covariance mu rho hr hc

def regularTensor (hr : FrameChange.Compatible rho) (hc : BeltramiEnergy.Compatible mu)
    (hh : Harmonic mu rho) : RegularTensorSection :=
  H0PrimitiveGlobalRegularity.toRegularSection (quadraticSection mu rho hr hc hh)

theorem regular_coefficient (hr : FrameChange.Compatible rho) (hc : BeltramiEnergy.Compatible mu)
    (hh : Harmonic mu rho) (i : Bool) (k : Kind) (p : Space) (hp : p∈(chart i k).source) :
    coefficientAt (regularTensor mu rho hr hc hh) i k p=localQuadratic mu rho i k ⟨p,hp⟩ := by
  have h := H0PrimitiveInverse.eval_from_on_chart (regularTensor mu rho hr hc hh) i k p hp
  change eval (H0PrimitiveInverse.fromRegularSection
    (H0PrimitiveGlobalRegularity.toRegularSection (quadraticSection mu rho hr hc hh))) i k (chart i k p)=_ at h
  rw [H0PrimitiveInverse.fromRegularSection_toRegularSection] at h
  rw [← h]
  exact parameter_on_chart mu rho i k p hp

theorem local_recovery (hr : FrameChange.Compatible rho) (hc : BeltramiEnergy.Compatible mu)
    (hh : Harmonic mu rho) (hpos : ∀ i k p,0<rho i k p)
    (i : Bool) (k : Kind) (p : FrameRegularity.Patch i k) :
    WPDiskHarmonicPullback.localBeltrami (regularTensor mu rho hr hc hh) rho i k p=mu i k p := by
  unfold WPDiskHarmonicPullback.localBeltrami
  rw [regular_coefficient mu rho hr hc hh i k p.val p.property]
  exact normalized_inverse _ _ (ne_of_gt (hpos i k p))

theorem local_recovery_family (hr : FrameChange.Compatible rho) (hc : BeltramiEnergy.Compatible mu)
    (hh : Harmonic mu rho) (hpos : ∀ i k p,0<rho i k p) :
    WPDiskHarmonicPullback.localBeltrami (regularTensor mu rho hr hc hh) rho=mu := by
  funext i k p
  exact local_recovery mu rho hr hc hh hpos i k p

def realTensor (hr : FrameChange.Compatible rho) (hc : BeltramiEnergy.Compatible mu)
    (hh : Harmonic mu rho) : H0RealHolomorphic.RealHolomorphicSection :=
  H0RealHolomorphicInverse.toRealHolomorphic (regularTensor mu rho hr hc hh)

theorem recover_complex (hr : FrameChange.Compatible rho) (hc : BeltramiEnergy.Compatible mu)
    (hh : Harmonic mu rho) :
    H0RealHolomorphicInverse.fromRealHolomorphic (realTensor mu rho hr hc hh)=
      regularTensor mu rho hr hc hh :=
  H0RealHolomorphicInverse.fromRealHolomorphic_toRealHolomorphic _

theorem selected_recovery (C : MeasurableFrame.Cover) (hr : FrameChange.Compatible rho)
    (hc : BeltramiEnergy.Compatible mu) (hh : Harmonic mu rho) (hpos : ∀ i k p,0<rho i k p) :
    WPDiskNativeEvaluation.field C rho (realTensor mu rho hr hc hh)=BeltramiEnergy.selected C mu := by
  unfold WPDiskNativeEvaluation.field
  rw [recover_complex mu rho hr hc hh,local_recovery_family mu rho hr hc hh hpos]

theorem selected_measurable (C : MeasurableFrame.Cover) (hr : FrameChange.Compatible rho)
    (hc : BeltramiEnergy.Compatible mu) (hh : Harmonic mu rho) (hpos : ∀ i k p,0<rho i k p)
    (hm : ∀ i k,Measurable (rho i k)) : Measurable (BeltramiEnergy.selected C mu) := by
  have h := WPDiskHarmonicPullback.selected_measurable (regularTensor mu rho hr hc hh) C rho hm
  simpa only [local_recovery_family mu rho hr hc hh hpos] using h

theorem normalized_harmonic (s : RegularTensorSection) (hpos : ∀ i k p,0<rho i k p) :
    Harmonic (WPDiskHarmonicPullback.localBeltrami s rho) rho := by
  intro i k
  apply (WPDiskHarmonicPullback.recoveredParameter_holomorphic s rho hpos i k).congr
  intro w hw
  simp only [H0QuadraticSectionsPrepared.extend,parameterCoefficients,localQuadratic,parameterPoint,
    WPDiskHarmonicPullback.recoveredParameter,dif_pos hw]

theorem zero_harmonic : Harmonic (fun _ _ _ => 0) rho := by
  intro i k
  have he : extend (parameterCoefficients (fun _ _ _ => 0) rho) i k=(fun _ => 0) := by
    funext w
    simp [H0QuadraticSectionsPrepared.extend,parameterCoefficients,localQuadratic]
  rw [he]
  exact differentiableOn_const _

theorem regular_roundtrip (s : RegularTensorSection) (hr : FrameChange.Compatible rho)
    (hpos : ∀ i k p,0<rho i k p) :
    regularTensor (WPDiskHarmonicPullback.localBeltrami s rho) rho hr
      (WPDiskHarmonicPullback.localBeltrami_compatible s rho hr hpos)
      (normalized_harmonic rho s hpos)=s := by
  have hQ : quadraticSection (WPDiskHarmonicPullback.localBeltrami s rho) rho hr
      (WPDiskHarmonicPullback.localBeltrami_compatible s rho hr hpos)
      (normalized_harmonic rho s hpos)=H0PrimitiveInverse.fromRegularSection s := by
    apply section_ext
    funext i k w
    change (rho i k (parameterPoint i k w):ℂ)*
      conj (WPDiskHarmonicPullback.localBeltrami s rho i k (parameterPoint i k w))=
      coefficientAt s i k ((chart i k).symm w.val)
    exact WPDiskHarmonicPullback.localBeltrami_recovery s rho i k _ (ne_of_gt (hpos _ _ _))
  change H0PrimitiveGlobalRegularity.toRegularSection _=s
  rw [hQ]
  exact H0PrimitiveInverse.toRegularSection_fromRegularSection s

section Native
variable (C : MeasurableFrame.Cover) (hr : FrameChange.Compatible rho)
    (hc : BeltramiEnergy.Compatible mu) (hh : Harmonic mu rho)
    (hpos : ∀ i k p,0<rho i k p) (hm : ∀ i k,Measurable (rho i k))
    (g0 : RiemannianBundle (fun p : Space => TangentSpace Ir p))
    (hbase : ∀ p v w,g0.g.inner p v w=FrameChange.assembledMetric C rho p v w)
    (Γ0 : Subgroup (ℍ ≃ᵢ ℍ)) (h0 : ThinPartAmbientCharts.LocalDisjoint Γ0)
    (ha0 : ThinPartAmbientCharts.AnalyticAction Γ0) (pr0 : ℍ → Space)
    (e0 : ThinPartEmbeddedCollar.Ambient Γ0 ≃ₜ Space)
    (ep0 : ∀ z,e0 (ThinPartEmbeddedCollar.ambientProjection Γ0 z)=pr0 z)
    (sm0 : letI := LocalMaximalityCurveModelVolume.baseMetric
      letI := ThinPartRealModel.chartedSpace Space
      IsLocalDiffeomorph Ir P ω pr0)
    (hg0 : ∀ (z : ℍ) (v w : TangentSpace Ir z),g0.g.inner (pr0 z)
      (mfderiv Ir Ir pr0 z v) (mfderiv Ir Ir pr0 z w)=
      ThinPartFermi.upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z w))
    (sys : ℝ) (hsys0 : 0<sys)
    (hsys : ENNReal.ofReal sys≤ThinPartClosedLoops.c1Systole Γ0 h0 ha0)
include hr hc hh hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
/-- EVERY-point evaluation for an independently harmonic compatible local family. -/
theorem native_evaluation {k : ℝ} (hk : 0≤k)
    (hb : ∀ᵐ p ∂LocalMaximalityCurveDensityTransport.sourceVolume g0 Γ0 h0 e0,
      ‖BeltramiEnergy.selected C mu p‖≤k) (p : Space) :
    ‖BeltramiEnergy.selected C mu p‖^2*LocalMaximalityWPNorm.evaluationMass sys≤
      LocalMaximalityWPNorm.wpNormSq (LocalMaximalityCurveDensityTransport.sourceVolume g0 Γ0 h0 e0)
        (BeltramiEnergy.selected C mu) := by
  have hf := selected_recovery mu rho C hr hc hh hpos
  have hb' : ∀ᵐ p ∂LocalMaximalityCurveDensityTransport.sourceVolume g0 Γ0 h0 e0,
      ‖WPDiskNativeEvaluation.field C rho (realTensor mu rho hr hc hh) p‖≤k := by
    simpa only [hf] using hb
  have h := WPDiskNativeEvaluation.native_evaluation (C := C) (rho := rho) (hr := hr) (hpos := hpos)
    (hm := hm) (g0 := g0) (hbase := hbase) (Γ0 := Γ0) (h0 := h0) (ha0 := ha0) (pr0 := pr0)
    (e0 := e0) (ep0 := ep0) (sm0 := sm0) (hg0 := hg0) (H := realTensor mu rho hr hc hh)
    (sys := sys) (hsys0 := hsys0) (hsys := hsys) hk hb' p
  simpa only [hf] using h

include hr hc hh hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem native_sup_bound {k : ℝ} (hk : 0≤k)
    (hb : ∀ᵐ p ∂LocalMaximalityCurveDensityTransport.sourceVolume g0 Γ0 h0 e0,
      ‖BeltramiEnergy.selected C mu p‖≤k) :
    (⨆ p,‖BeltramiEnergy.selected C mu p‖)≤LocalMaximalityWPNorm.evaluationConstant sys*
      LocalMaximalityWPNorm.wpNorm (LocalMaximalityCurveDensityTransport.sourceVolume g0 Γ0 h0 e0)
        (BeltramiEnergy.selected C mu) := by
  have hf := selected_recovery mu rho C hr hc hh hpos
  have hb' : ∀ᵐ p ∂LocalMaximalityCurveDensityTransport.sourceVolume g0 Γ0 h0 e0,
      ‖WPDiskNativeEvaluation.field C rho (realTensor mu rho hr hc hh) p‖≤k := by
    simpa only [hf] using hb
  have h := WPDiskNativeEvaluation.native_sup_bound (C := C) (rho := rho) (hr := hr) (hpos := hpos)
    (hm := hm) (g0 := g0) (hbase := hbase) (Γ0 := Γ0) (h0 := h0) (ha0 := ha0) (pr0 := pr0)
    (e0 := e0) (ep0 := ep0) (sm0 := sm0) (hg0 := hg0) (H := realTensor mu rho hr hc hh)
    (sys := sys) (hsys0 := hsys0) (hsys := hsys) hk hb'
  simpa only [hf] using h
end Native
end Bolza.WPHarmonicTensorAdmission

run_cmd do
  for n in [
      ``Bolza.WPHarmonicTensorAdmission.inverse_covariance,
      ``Bolza.WPHarmonicTensorAdmission.normalized_inverse,
      ``Bolza.WPHarmonicTensorAdmission.conjugate_scalar,
      ``Bolza.WPHarmonicTensorAdmission.parameterPoint,
      ``Bolza.WPHarmonicTensorAdmission.localQuadratic,
      ``Bolza.WPHarmonicTensorAdmission.parameterCoefficients,
      ``Bolza.WPHarmonicTensorAdmission.Harmonic,
      ``Bolza.WPHarmonicTensorAdmission.parameter_on_chart,
      ``Bolza.WPHarmonicTensorAdmission.local_covariance,
      ``Bolza.WPHarmonicTensorAdmission.parameter_covariance,
      ``Bolza.WPHarmonicTensorAdmission.quadraticSection,
      ``Bolza.WPHarmonicTensorAdmission.regularTensor,
      ``Bolza.WPHarmonicTensorAdmission.regular_coefficient,
      ``Bolza.WPHarmonicTensorAdmission.local_recovery,
      ``Bolza.WPHarmonicTensorAdmission.local_recovery_family,
      ``Bolza.WPHarmonicTensorAdmission.realTensor,
      ``Bolza.WPHarmonicTensorAdmission.recover_complex,
      ``Bolza.WPHarmonicTensorAdmission.selected_recovery,
      ``Bolza.WPHarmonicTensorAdmission.selected_measurable,
      ``Bolza.WPHarmonicTensorAdmission.normalized_harmonic,
      ``Bolza.WPHarmonicTensorAdmission.zero_harmonic,
      ``Bolza.WPHarmonicTensorAdmission.regular_roundtrip,
      ``Bolza.WPHarmonicTensorAdmission.native_evaluation,
      ``Bolza.WPHarmonicTensorAdmission.native_sup_bound] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in value"

#print Bolza.WPHarmonicTensorAdmission.inverse_covariance
#print axioms Bolza.WPHarmonicTensorAdmission.inverse_covariance
#print Bolza.WPHarmonicTensorAdmission.normalized_inverse
#print axioms Bolza.WPHarmonicTensorAdmission.normalized_inverse
#print Bolza.WPHarmonicTensorAdmission.conjugate_scalar
#print axioms Bolza.WPHarmonicTensorAdmission.conjugate_scalar
#print Bolza.WPHarmonicTensorAdmission.parameterPoint
#print axioms Bolza.WPHarmonicTensorAdmission.parameterPoint
#print Bolza.WPHarmonicTensorAdmission.localQuadratic
#print axioms Bolza.WPHarmonicTensorAdmission.localQuadratic
#print Bolza.WPHarmonicTensorAdmission.parameterCoefficients
#print axioms Bolza.WPHarmonicTensorAdmission.parameterCoefficients
#print Bolza.WPHarmonicTensorAdmission.Harmonic
#print axioms Bolza.WPHarmonicTensorAdmission.Harmonic
#print Bolza.WPHarmonicTensorAdmission.parameter_on_chart
#print axioms Bolza.WPHarmonicTensorAdmission.parameter_on_chart
#print Bolza.WPHarmonicTensorAdmission.local_covariance
#print axioms Bolza.WPHarmonicTensorAdmission.local_covariance
#print Bolza.WPHarmonicTensorAdmission.parameter_covariance
#print axioms Bolza.WPHarmonicTensorAdmission.parameter_covariance
#print Bolza.WPHarmonicTensorAdmission.quadraticSection
#print axioms Bolza.WPHarmonicTensorAdmission.quadraticSection
#print Bolza.WPHarmonicTensorAdmission.regularTensor
#print axioms Bolza.WPHarmonicTensorAdmission.regularTensor
#print Bolza.WPHarmonicTensorAdmission.regular_coefficient
#print axioms Bolza.WPHarmonicTensorAdmission.regular_coefficient
#print Bolza.WPHarmonicTensorAdmission.local_recovery
#print axioms Bolza.WPHarmonicTensorAdmission.local_recovery
#print Bolza.WPHarmonicTensorAdmission.local_recovery_family
#print axioms Bolza.WPHarmonicTensorAdmission.local_recovery_family
#print Bolza.WPHarmonicTensorAdmission.realTensor
#print axioms Bolza.WPHarmonicTensorAdmission.realTensor
#print Bolza.WPHarmonicTensorAdmission.recover_complex
#print axioms Bolza.WPHarmonicTensorAdmission.recover_complex
#print Bolza.WPHarmonicTensorAdmission.selected_recovery
#print axioms Bolza.WPHarmonicTensorAdmission.selected_recovery
#print Bolza.WPHarmonicTensorAdmission.selected_measurable
#print axioms Bolza.WPHarmonicTensorAdmission.selected_measurable
#print Bolza.WPHarmonicTensorAdmission.normalized_harmonic
#print axioms Bolza.WPHarmonicTensorAdmission.normalized_harmonic
#print Bolza.WPHarmonicTensorAdmission.zero_harmonic
#print axioms Bolza.WPHarmonicTensorAdmission.zero_harmonic
#print Bolza.WPHarmonicTensorAdmission.regular_roundtrip
#print axioms Bolza.WPHarmonicTensorAdmission.regular_roundtrip
#print Bolza.WPHarmonicTensorAdmission.native_evaluation
#print axioms Bolza.WPHarmonicTensorAdmission.native_evaluation
#print Bolza.WPHarmonicTensorAdmission.native_sup_bound
#print axioms Bolza.WPHarmonicTensorAdmission.native_sup_bound
