/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeBeltramiField
public import Mathlib.Algebra.Module.TransferInstance
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Bolza.WPNativeBeltramiComplex
open Complex Metric Set Topology Filter Bundle MeasureTheory
open scoped ContDiff Manifold ComplexConjugate UpperHalfPlane ENNReal
open GluedCurve CurveAtlas LocalConformalFrame FrameChange
open WPNativeBeltramiField
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)

/-- The existing field alias has its actual pointwise additive group. -/
@[instance_reducible]
def fieldAddCommGroup : AddCommGroup Field := by
  unfold WPNativeBeltramiField.Field
  infer_instance
attribute [local instance] fieldAddCommGroup

/-- Actual tangent scalar multiplication in one genuine chart. -/
def localScalar (i : Bool) (k : Kind) (p : Space) (hp : p∈(chart i k).source) (a : ℂ) :
    TangentSpace Ir p →L[ℝ] TangentSpace Ir p :=
  (coordinates i k p hp).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.mul ℝ ℂ a).comp (coordinates i k p hp).toContinuousLinearMap)

theorem localScalar_coordinates (i : Bool) (k : Kind) (p : Space)
    (hp : p∈(chart i k).source) (a : ℂ) (v : TangentSpace Ir p) :
    coordinates i k p hp (localScalar i k p hp a v)=a*coordinates i k p hp v := by
  exact (coordinates i k p hp).apply_symm_apply _

theorem localScalar_agree (i j : Bool) (k l : Kind) (p : Space)
    (hp : p∈(chart i k).source) (hq : p∈(chart j l).source) (a : ℂ) :
    localScalar i k p hp a=localScalar j l p hq a := by
  apply ContinuousLinearMap.ext
  intro v
  apply (coordinates j l p hq).injective
  rw [coordinates_change i j k l p hp hq,localScalar_coordinates,
    localScalar_coordinates,coordinates_change i j k l p hp hq]
  ring

/-- Actual finite-cover selection; overlap agreement will remove the choice. -/
def scalar (C : MeasurableFrame.Cover) (a : ℂ) : Field := fun p =>
  let j := Classical.choose (C.mem_cell p)
  let q : C.cell j := ⟨p,Classical.choose_spec (C.mem_cell p)⟩
  localScalar (C.side j) (C.kind j) p (C.cellLift j q).property a

theorem scalar_in_chart (C : MeasurableFrame.Cover) (a : ℂ) (i : Bool) (k : Kind)
    (p : Space) (hp : p∈(chart i k).source) : scalar C a p=localScalar i k p hp a := by
  unfold scalar
  exact localScalar_agree _ i _ k p _ hp a

theorem scalar_coordinates (C : MeasurableFrame.Cover) (a : ℂ) (i : Bool) (k : Kind)
    (p : Space) (hp : p∈(chart i k).source) (v : TangentSpace Ir p) :
    coordinates i k p hp (scalar C a p v)=a*coordinates i k p hp v := by
  rw [scalar_in_chart C a i k p hp,localScalar_coordinates]

theorem scalar_independent (C D : MeasurableFrame.Cover) (a : ℂ) : scalar C a=scalar D a := by
  funext p
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover p
  apply (coordinates i k p hp).injective
  rw [scalar_coordinates C,scalar_coordinates D]

/-- Constructed tangent complex structure, no global J law is assumed. -/
def J (C : MeasurableFrame.Cover) : Field := scalar C I

theorem J_square (C : MeasurableFrame.Cover) (p : Space) (v : TangentSpace Ir p) :
    J C p (J C p v)= -v := by
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover p
  apply (coordinates i k p hp).injective
  change coordinates i k p hp (scalar C I p (scalar C I p v))=_
  rw [scalar_coordinates,scalar_coordinates,map_neg,←mul_assoc,←pow_two,Complex.I_sq,neg_one_mul]

theorem J_independent (C D : MeasurableFrame.Cover) : J C=J D := scalar_independent C D I

/-- Natural output scalar action on the actual real endomorphism field. -/
def act (C : MeasurableFrame.Cover) (a : ℂ) (F : Field) : Field := fun p =>
  (scalar C a p).comp (F p)

theorem act_coordinates (C : MeasurableFrame.Cover) (a : ℂ) (F : Field)
    (i : Bool) (k : Kind) (p : Space) (hp : p∈(chart i k).source) (v : TangentSpace Ir p) :
    coordinates i k p hp (act C a F p v)=a*coordinates i k p hp (F p v) :=
  scalar_coordinates C a i k p hp (F p v)

theorem act_geometric (C : MeasurableFrame.Cover) (a : ℂ) (F : Field) (p : Space)
    (v : TangentSpace Ir p) : act C a F p v=a.re • F p v+a.im • J C p (F p v) := by
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover p
  apply (coordinates i k p hp).injective
  rw [act_coordinates,map_add,map_smul,map_smul]
  change a*coordinates i k p hp (F p v)=
    a.re • coordinates i k p hp (F p v)+a.im • coordinates i k p hp (scalar C I p (F p v))
  rw [scalar_coordinates]
  apply Complex.ext <;>
    simp [Complex.real_smul,Complex.mul_re,Complex.mul_im] <;> ring

theorem chartMap_act (C : MeasurableFrame.Cover) (a : ℂ) (F : Field) (i : Bool) (k : Kind)
    (p : Space) (hp : p∈(chart i k).source) (z : ℂ) :
    chartMap (act C a F) i k p hp z=a*chartMap F i k p hp z :=
  act_coordinates C a F i k p hp ((coordinates i k p hp).symm z)

theorem coefficients_act (C : MeasurableFrame.Cover) (a : ℂ) (F : Field) :
    coefficients (act C a F)=a • coefficients F := by
  funext i k p
  exact chartMap_act C a F i k p.val p.property 1

theorem act_antiI (C : MeasurableFrame.Cover) (a : ℂ) (F : Field) (hF : AntiI F) :
    AntiI (act C a F) := by
  intro i k p
  rw [chartMap_act,chartMap_act,hF i k p]
  ring

theorem chartMap_add (F G : Field) (i : Bool) (k : Kind) (p : Space)
    (hp : p∈(chart i k).source) (z : ℂ) :
    chartMap (F+G) i k p hp z=chartMap F i k p hp z+chartMap G i k p hp z := by
  change coordinates i k p hp (F p ((coordinates i k p hp).symm z)+
    G p ((coordinates i k p hp).symm z))=_
  exact map_add _ _ _

theorem chartMap_neg (F : Field) (i : Bool) (k : Kind) (p : Space)
    (hp : p∈(chart i k).source) (z : ℂ) :
    chartMap (-F) i k p hp z= -chartMap F i k p hp z := by
  change coordinates i k p hp (-F p ((coordinates i k p hp).symm z))=_
  exact map_neg _ _

theorem coefficients_zero : coefficients (0 : Field)=0 := by
  funext i k p
  change coordinates i k p.val p.property (0:TangentSpace Ir p.val)=0
  exact map_zero _

theorem coefficients_add (F G : Field) : coefficients (F+G)=coefficients F+coefficients G := by
  funext i k p
  exact chartMap_add F G i k p.val p.property 1

theorem coefficients_neg (F : Field) : coefficients (-F)= -coefficients F := by
  funext i k p
  exact chartMap_neg F i k p.val p.property 1

/-- Independent compatibility and genuine holomorphy; no image or AE budget. -/
def families (rho : ∀ i k,FrameRegularity.Patch i k → ℝ) : Submodule ℂ WPHarmonicNorm.LocalFamily where
  carrier := {mu | BeltramiEnergy.Compatible mu ∧ WPHarmonicTensorAdmission.Harmonic mu rho}
  zero_mem' := ⟨by intro i j k l p hp hq;simp,WPHarmonicTensorAdmission.zero_harmonic rho⟩
  add_mem' := fun hf hg => ⟨WPHarmonicNorm.compatible_add hf.1 hg.1,WPHarmonicNorm.harmonic_add rho hf.2 hg.2⟩
  smul_mem' := fun a _ hf => ⟨WPHarmonicNorm.compatible_smul a hf.1,WPHarmonicNorm.harmonic_smul rho a hf.2⟩

/-- Independent REAL intrinsic field conditions, not a selected coefficient image. -/
def fields (rho : ∀ i k,FrameRegularity.Patch i k → ℝ) : AddSubgroup Field where
  carrier := {F | AntiI F ∧ Harmonic F rho}
  zero_mem' := by
    constructor
    · intro i k p
      change coordinates i k p.val p.property (0:TangentSpace Ir p.val)=
        -I*coordinates i k p.val p.property (0:TangentSpace Ir p.val)
      simp
    · change WPHarmonicTensorAdmission.Harmonic (coefficients (0:Field)) rho
      rw [coefficients_zero]
      exact WPHarmonicTensorAdmission.zero_harmonic rho
  add_mem' := by
    intro F G hF hG
    constructor
    · intro i k p
      rw [chartMap_add,chartMap_add,hF.1 i k p,hG.1 i k p]
      ring
    · change WPHarmonicTensorAdmission.Harmonic (coefficients (F+G)) rho
      rw [coefficients_add]
      exact WPHarmonicNorm.harmonic_add rho hF.2 hG.2
  neg_mem' := by
    intro F hF
    constructor
    · intro i k p
      rw [chartMap_neg,chartMap_neg,hF.1 i k p]
      ring
    · change WPHarmonicTensorAdmission.Harmonic (coefficients (-F)) rho
      rw [coefficients_neg]
      simpa only [neg_one_smul] using WPHarmonicNorm.harmonic_smul rho (-1:ℂ) hF.2

def coefficientsAddEquiv (rho : ∀ i k,FrameRegularity.Patch i k → ℝ) : fields rho ≃+ families rho where
  toFun F := ⟨coefficients F.val,compatible F.val F.property.1,F.property.2⟩
  invFun f := ⟨forward f.val MeasurableFrame.canonicalCover,
    forward_antiI f.val f.property.1 _,(harmonic_forward f.val f.property.1 rho _).mpr f.property.2⟩
  left_inv F := Subtype.ext (forward_coefficients F.val F.property.1 _)
  right_inv f := Subtype.ext (coefficients_forward f.val f.property.1 _)
  map_add' F G := Subtype.ext (coefficients_add F.val G.val)

@[instance_reducible]
def complexModule (rho : ∀ i k,FrameRegularity.Patch i k → ℝ) : Module ℂ (fields rho) :=
  (coefficientsAddEquiv rho).module ℂ
attribute [local instance] complexModule

def coefficientsLinearEquiv (rho : ∀ i k,FrameRegularity.Patch i k → ℝ) :
    fields rho ≃ₗ[ℂ] families rho := (coefficientsAddEquiv rho).linearEquiv ℂ

def actField (rho : ∀ i k,FrameRegularity.Patch i k → ℝ) (a : ℂ) (F : fields rho) : fields rho :=
  ⟨act MeasurableFrame.canonicalCover a F.val,act_antiI _ a F.val F.property.1,by
    change WPHarmonicTensorAdmission.Harmonic (coefficients (act _ a F.val)) rho
    rw [coefficients_act]
    exact WPHarmonicNorm.harmonic_smul rho a F.property.2⟩

theorem smul_eq_actField (rho : ∀ i k,FrameRegularity.Patch i k → ℝ) (a : ℂ) (F : fields rho) :
    a • F=actField rho a F := by
  apply (coefficientsAddEquiv rho).injective
  apply Subtype.ext
  have h := congrArg Subtype.val ((coefficientsLinearEquiv rho).map_smul a F)
  change coefficients (a • F).val=a • coefficients F.val at h
  change coefficients (a • F).val=coefficients (act _ a F.val)
  rw [coefficients_act]
  exact h

theorem smul_geometric (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
    (a : ℂ) (F : fields rho) (C : MeasurableFrame.Cover) (p : Space) (v : TangentSpace Ir p) :
    (a • F).val p v=a.re • F.val p v+a.im • J C p (F.val p v) := by
  rw [smul_eq_actField]
  change act MeasurableFrame.canonicalCover a F.val p v=_
  rw [act_geometric,J_independent MeasurableFrame.canonicalCover C]

theorem pointNorm_smul (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
    (C : MeasurableFrame.Cover) (hr : FrameChange.Compatible rho)
    (g0 : RiemannianBundle (fun p : Space => TangentSpace Ir p))
    (hbase : ∀ p v w,g0.g.inner p v w=FrameChange.assembledMetric C rho p v w)
    (a : ℂ) (F : fields rho) (p : Space) :
    WPNativeBeltramiField.pointNorm (a • F).val g0 p=‖a‖*WPNativeBeltramiField.pointNorm F.val g0 p := by
  rw [WPNativeBeltramiField.pointNorm_eq (a • F).val (a • F).property.1 C rho hr g0 hbase,
    WPNativeBeltramiField.pointNorm_eq F.val F.property.1 C rho hr g0 hbase]
  have hc := congrArg Subtype.val ((coefficientsLinearEquiv rho).map_smul a F)
  change coefficients (a • F).val=a • coefficients F.val at hc
  rw [hc,WPHarmonicNorm.selected_smul C a]
  exact norm_smul a (BeltramiEnergy.selected C (coefficients F.val) p)

section Native
variable (C : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
    (hr : FrameChange.Compatible rho) (hpos : ∀ i k p,0<rho i k p)
    (hm : ∀ i k,Measurable (rho i k))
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
      ThinPartFermi.upperMetric z (ThinPartFermiCovering.realTangent z v)
        (ThinPartFermiCovering.realTangent z w))
    (sys : ℝ) (hsys0 : 0<sys)
    (hsys : ENNReal.ofReal sys≤ThinPartClosedLoops.c1Systole Γ0 h0 ha0)
local notation "μ0" => LocalMaximalityCurveDensityTransport.sourceVolume g0 Γ0 h0 e0
local notation "K" => fields rho
local notation "H" => WPHarmonicNorm.boundedHarmonics C rho μ0

/-- Membership in the old bounded carrier is DERIVED from the independent field. -/
def toBounded : K →ₗ[ℂ] H where
  toFun F := ⟨coefficients F.val,
    (WPHarmonicBoundedness.bounded_iff_compatible_harmonic C rho hr hpos g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys μ0 _).mpr
      ⟨compatible F.val F.property.1,F.property.2⟩⟩
  map_add' F G := Subtype.ext (coefficients_add F.val G.val)
  map_smul' a F := by
    apply Subtype.ext
    change coefficients (a • F).val=a • coefficients F.val
    have hh := congrArg (fun f : families rho => (f : WPHarmonicNorm.LocalFamily))
      ((coefficientsLinearEquiv rho).map_smul a F)
    change coefficients (a • F).val=a • coefficients F.val at hh
    exact hh

include hr hpos hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem toBounded_injective : Function.Injective (toBounded C rho hr hpos g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys) := by
  intro F G h
  apply (coefficientsAddEquiv rho).injective
  apply Subtype.ext
  have hh := congrArg (fun f : H => (f : WPHarmonicNorm.LocalFamily)) h
  change coefficients F.val=coefficients G.val at hh
  exact hh

local notation "L" => toBounded C rho hr hpos g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
local notation "N0" => WPHarmonicNorm.nativeNormedGroup C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
local notation "V0" => WPHarmonicNorm.nativeNormedSpace C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys

@[instance_reducible]
def nativeNormedGroup : NormedAddCommGroup K := by
  letI := N0
  exact NormedAddCommGroup.induced K H (L).toAddMonoidHom
    (toBounded_injective C rho hr hpos g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys)
local notation "N" => nativeNormedGroup C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys

@[instance_reducible]
def nativeNormedSpace : letI := N;NormedSpace ℂ K := by
  letI := N0
  letI := V0
  letI := N
  exact NormedSpace.induced ℂ K H L
local notation "V" => nativeNormedSpace C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem norm_native_wp (F : K) : letI := N;‖F‖=Real.sqrt (WPNativeBeltramiField.wpNormSq F.val g0 μ0) := by
  letI := N0
  letI := N
  change ‖L F‖=_
  rw [WPHarmonicNorm.norm_native_wp C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys]
  change Real.sqrt (LocalMaximalityWPNorm.wpNormSq μ0 (BeltramiEnergy.selected C (coefficients F.val)))=_
  rw [WPNativeBeltramiField.wpNormSq_eq F.val F.property.1 C rho hr g0 hbase]

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem native_finite_real : letI := N;letI := V;
    letI := NormedSpace.restrictScalars ℝ ℂ K;FiniteDimensional ℝ K := by
  letI := N
  letI := V
  letI := NormedSpace.restrictScalars ℝ ℂ K
  letI := WPHarmonicNorm.finite_real C rho μ0 hr hpos
  exact FiniteDimensional.of_injective ((L).restrictScalars ℝ)
    (toBounded_injective C rho hr hpos g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys)

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem native_complete : letI := N;letI := V;
    @CompleteSpace K (N).toUniformSpace := by
  letI := N
  letI : UniformSpace K := (N).toUniformSpace
  letI := V
  letI := NormedSpace.restrictScalars ℝ ℂ K
  letI := native_finite_real C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
  exact FiniteDimensional.completeSpace ℝ K

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem native_sup_bound (F : K) : letI := N;
    (⨆ p,WPNativeBeltramiField.pointNorm F.val g0 p)≤LocalMaximalityWPNorm.evaluationConstant sys*‖F‖ := by
  letI := N
  rw [norm_native_wp C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys]
  exact WPNativeBeltramiField.native_sup_bound F.val F.property.1 C rho hr hpos hm F.property.2
    g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
end Native
end Bolza.WPNativeBeltramiComplex

run_cmd do
  for n in [
      ``Bolza.WPNativeBeltramiComplex.fieldAddCommGroup,
      ``Bolza.WPNativeBeltramiComplex.localScalar,
      ``Bolza.WPNativeBeltramiComplex.localScalar_coordinates,
      ``Bolza.WPNativeBeltramiComplex.localScalar_agree,
      ``Bolza.WPNativeBeltramiComplex.scalar,
      ``Bolza.WPNativeBeltramiComplex.scalar_in_chart,
      ``Bolza.WPNativeBeltramiComplex.scalar_coordinates,
      ``Bolza.WPNativeBeltramiComplex.scalar_independent,
      ``Bolza.WPNativeBeltramiComplex.J,
      ``Bolza.WPNativeBeltramiComplex.J_square,
      ``Bolza.WPNativeBeltramiComplex.J_independent,
      ``Bolza.WPNativeBeltramiComplex.act,
      ``Bolza.WPNativeBeltramiComplex.act_coordinates,
      ``Bolza.WPNativeBeltramiComplex.act_geometric,
      ``Bolza.WPNativeBeltramiComplex.chartMap_act,
      ``Bolza.WPNativeBeltramiComplex.coefficients_act,
      ``Bolza.WPNativeBeltramiComplex.act_antiI,
      ``Bolza.WPNativeBeltramiComplex.chartMap_add,
      ``Bolza.WPNativeBeltramiComplex.chartMap_neg,
      ``Bolza.WPNativeBeltramiComplex.coefficients_zero,
      ``Bolza.WPNativeBeltramiComplex.coefficients_add,
      ``Bolza.WPNativeBeltramiComplex.coefficients_neg,
      ``Bolza.WPNativeBeltramiComplex.families,
      ``Bolza.WPNativeBeltramiComplex.fields,
      ``Bolza.WPNativeBeltramiComplex.coefficientsAddEquiv,
      ``Bolza.WPNativeBeltramiComplex.complexModule,
      ``Bolza.WPNativeBeltramiComplex.coefficientsLinearEquiv,
      ``Bolza.WPNativeBeltramiComplex.actField,
      ``Bolza.WPNativeBeltramiComplex.smul_eq_actField,
      ``Bolza.WPNativeBeltramiComplex.smul_geometric,
      ``Bolza.WPNativeBeltramiComplex.pointNorm_smul,
      ``Bolza.WPNativeBeltramiComplex.toBounded,
      ``Bolza.WPNativeBeltramiComplex.toBounded_injective,
      ``Bolza.WPNativeBeltramiComplex.nativeNormedGroup,
      ``Bolza.WPNativeBeltramiComplex.nativeNormedSpace,
      ``Bolza.WPNativeBeltramiComplex.norm_native_wp,
      ``Bolza.WPNativeBeltramiComplex.native_finite_real,
      ``Bolza.WPNativeBeltramiComplex.native_complete,
      ``Bolza.WPNativeBeltramiComplex.native_sup_bound] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in value"

#print Bolza.WPNativeBeltramiComplex.fieldAddCommGroup
#print axioms Bolza.WPNativeBeltramiComplex.fieldAddCommGroup
#print Bolza.WPNativeBeltramiComplex.localScalar
#print axioms Bolza.WPNativeBeltramiComplex.localScalar
#print Bolza.WPNativeBeltramiComplex.localScalar_coordinates
#print axioms Bolza.WPNativeBeltramiComplex.localScalar_coordinates
#print Bolza.WPNativeBeltramiComplex.localScalar_agree
#print axioms Bolza.WPNativeBeltramiComplex.localScalar_agree
#print Bolza.WPNativeBeltramiComplex.scalar
#print axioms Bolza.WPNativeBeltramiComplex.scalar
#print Bolza.WPNativeBeltramiComplex.scalar_in_chart
#print axioms Bolza.WPNativeBeltramiComplex.scalar_in_chart
#print Bolza.WPNativeBeltramiComplex.scalar_coordinates
#print axioms Bolza.WPNativeBeltramiComplex.scalar_coordinates
#print Bolza.WPNativeBeltramiComplex.scalar_independent
#print axioms Bolza.WPNativeBeltramiComplex.scalar_independent
#print Bolza.WPNativeBeltramiComplex.J
#print axioms Bolza.WPNativeBeltramiComplex.J
#print Bolza.WPNativeBeltramiComplex.J_square
#print axioms Bolza.WPNativeBeltramiComplex.J_square
#print Bolza.WPNativeBeltramiComplex.J_independent
#print axioms Bolza.WPNativeBeltramiComplex.J_independent
#print Bolza.WPNativeBeltramiComplex.act
#print axioms Bolza.WPNativeBeltramiComplex.act
#print Bolza.WPNativeBeltramiComplex.act_coordinates
#print axioms Bolza.WPNativeBeltramiComplex.act_coordinates
#print Bolza.WPNativeBeltramiComplex.act_geometric
#print axioms Bolza.WPNativeBeltramiComplex.act_geometric
#print Bolza.WPNativeBeltramiComplex.chartMap_act
#print axioms Bolza.WPNativeBeltramiComplex.chartMap_act
#print Bolza.WPNativeBeltramiComplex.coefficients_act
#print axioms Bolza.WPNativeBeltramiComplex.coefficients_act
#print Bolza.WPNativeBeltramiComplex.act_antiI
#print axioms Bolza.WPNativeBeltramiComplex.act_antiI
#print Bolza.WPNativeBeltramiComplex.chartMap_add
#print axioms Bolza.WPNativeBeltramiComplex.chartMap_add
#print Bolza.WPNativeBeltramiComplex.chartMap_neg
#print axioms Bolza.WPNativeBeltramiComplex.chartMap_neg
#print Bolza.WPNativeBeltramiComplex.coefficients_zero
#print axioms Bolza.WPNativeBeltramiComplex.coefficients_zero
#print Bolza.WPNativeBeltramiComplex.coefficients_add
#print axioms Bolza.WPNativeBeltramiComplex.coefficients_add
#print Bolza.WPNativeBeltramiComplex.coefficients_neg
#print axioms Bolza.WPNativeBeltramiComplex.coefficients_neg
#print Bolza.WPNativeBeltramiComplex.families
#print axioms Bolza.WPNativeBeltramiComplex.families
#print Bolza.WPNativeBeltramiComplex.fields
#print axioms Bolza.WPNativeBeltramiComplex.fields
#print Bolza.WPNativeBeltramiComplex.coefficientsAddEquiv
#print axioms Bolza.WPNativeBeltramiComplex.coefficientsAddEquiv
#print Bolza.WPNativeBeltramiComplex.complexModule
#print axioms Bolza.WPNativeBeltramiComplex.complexModule
#print Bolza.WPNativeBeltramiComplex.coefficientsLinearEquiv
#print axioms Bolza.WPNativeBeltramiComplex.coefficientsLinearEquiv
#print Bolza.WPNativeBeltramiComplex.actField
#print axioms Bolza.WPNativeBeltramiComplex.actField
#print Bolza.WPNativeBeltramiComplex.smul_eq_actField
#print axioms Bolza.WPNativeBeltramiComplex.smul_eq_actField
#print Bolza.WPNativeBeltramiComplex.smul_geometric
#print axioms Bolza.WPNativeBeltramiComplex.smul_geometric
#print Bolza.WPNativeBeltramiComplex.pointNorm_smul
#print axioms Bolza.WPNativeBeltramiComplex.pointNorm_smul
#print Bolza.WPNativeBeltramiComplex.toBounded
#print axioms Bolza.WPNativeBeltramiComplex.toBounded
#print Bolza.WPNativeBeltramiComplex.toBounded_injective
#print axioms Bolza.WPNativeBeltramiComplex.toBounded_injective
#print Bolza.WPNativeBeltramiComplex.nativeNormedGroup
#print axioms Bolza.WPNativeBeltramiComplex.nativeNormedGroup
#print Bolza.WPNativeBeltramiComplex.nativeNormedSpace
#print axioms Bolza.WPNativeBeltramiComplex.nativeNormedSpace
#print Bolza.WPNativeBeltramiComplex.norm_native_wp
#print axioms Bolza.WPNativeBeltramiComplex.norm_native_wp
#print Bolza.WPNativeBeltramiComplex.native_finite_real
#print axioms Bolza.WPNativeBeltramiComplex.native_finite_real
#print Bolza.WPNativeBeltramiComplex.native_complete
#print axioms Bolza.WPNativeBeltramiComplex.native_complete
#print Bolza.WPNativeBeltramiComplex.native_sup_bound
#print axioms Bolza.WPNativeBeltramiComplex.native_sup_bound
