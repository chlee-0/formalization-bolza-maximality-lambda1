/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeAmbientL2
public import Mathlib.Analysis.Normed.Module.TransferInstance
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Bolza.WPNativeAmbientHilbert
open Complex Metric Set Topology Filter Bundle MeasureTheory
open scoped ContDiff Manifold ComplexConjugate UpperHalfPlane ENNReal RealInnerProductSpace
open GluedCurve CurveAtlas LocalConformalFrame FrameChange WPNativeBeltramiField WPNativeAmbientL2
attribute [local instance] WPNativeBeltramiComplex.fieldAddCommGroup
attribute [local instance] WPNativeBeltramiComplex.complexModule
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
section Metric
variable (C : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
    (hr : FrameChange.Compatible rho)
    (g0 : RiemannianBundle (fun p : Space => TangentSpace Ir p))
    (hbase : ∀ p v w,g0.g.inner p v w=FrameChange.assembledMetric C rho p v w)
    (vol : Measure Space)
local notation "Q" => Quotient (fiberSetoid g0 vol)
local notation "E" => representativeEquiv C rho hr g0 hbase vol

include hr hbase in
theorem square_integrable_of_memLp (F : Field) (hF : AntiI F)
    (h : MemLp (BeltramiEnergy.selected C (coefficients F)) 2 vol) :
    Integrable (pointNormSq F g0) vol := by
  have hi := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  change Integrable (fun p => pointNormSq F g0 p) vol
  simpa only [← pointNormSq_eq F hF C rho hr g0 hbase] using hi

def actualZero : Ambient g0 vol where
  field := 0
  antiI := by
    intro i k p
    change coordinates i k p.val p.property (0:TangentSpace Ir p.val)=
      -I*coordinates i k p.val p.property (0:TangentSpace Ir p.val)
    simp
  measurable := by
    intro i k
    rw [WPNativeBeltramiComplex.coefficients_zero]
    exact measurable_const
  square_integrable := by
    apply square_integrable_of_memLp C rho hr g0 hbase vol 0
    · intro i k p
      change coordinates i k p.val p.property (0:TangentSpace Ir p.val)=
        -I*coordinates i k p.val p.property (0:TangentSpace Ir p.val)
      simp
    · rw [WPNativeBeltramiComplex.coefficients_zero,WPHarmonicNorm.selected_zero]
      exact MemLp.zero

def actualAdd (F G : Ambient g0 vol) : Ambient g0 vol where
  field := F.field+G.field
  antiI := by
    intro i k p
    rw [WPNativeBeltramiComplex.chartMap_add,WPNativeBeltramiComplex.chartMap_add,
      F.antiI i k p,G.antiI i k p]
    ring
  measurable := by
    intro i k
    rw [WPNativeBeltramiComplex.coefficients_add]
    exact (F.measurable i k).add (G.measurable i k)
  square_integrable := by
    have ha : AntiI (F.field+G.field) := by
      intro i k p
      rw [WPNativeBeltramiComplex.chartMap_add,WPNativeBeltramiComplex.chartMap_add,
        F.antiI i k p,G.antiI i k p]
      ring
    apply square_integrable_of_memLp C rho hr g0 hbase vol _ ha
    rw [WPNativeBeltramiComplex.coefficients_add,WPHarmonicNorm.selected_add]
    exact (ambient_memLp C rho hr g0 hbase vol F).add (ambient_memLp C rho hr g0 hbase vol G)

/-- Canonical geometric output action; the cover here is not a phase hypothesis. -/
def actualSmul (a : ℂ) (F : Ambient g0 vol) : Ambient g0 vol where
  field := WPNativeBeltramiComplex.act MeasurableFrame.canonicalCover a F.field
  antiI := WPNativeBeltramiComplex.act_antiI _ a F.field F.antiI
  measurable := by
    intro i k
    rw [WPNativeBeltramiComplex.coefficients_act]
    exact measurable_const.mul (F.measurable i k)
  square_integrable := by
    apply square_integrable_of_memLp C rho hr g0 hbase vol _
      (WPNativeBeltramiComplex.act_antiI _ a F.field F.antiI)
    rw [WPNativeBeltramiComplex.coefficients_act,WPHarmonicNorm.selected_smul]
    exact (ambient_memLp C rho hr g0 hbase vol F).const_smul a

include hr hbase in
theorem actualSmul_geometric (a : ℂ) (F : Ambient g0 vol) (D : MeasurableFrame.Cover)
    (p : Space) (v : TangentSpace Ir p) :
    (actualSmul C rho hr g0 hbase vol a F).field p v=
      a.re • F.field p v+a.im • WPNativeBeltramiComplex.J D p (F.field p v) := by
  change WPNativeBeltramiComplex.act MeasurableFrame.canonicalCover a F.field p v=_
  rw [WPNativeBeltramiComplex.act_geometric,
    WPNativeBeltramiComplex.J_independent MeasurableFrame.canonicalCover D]

def actualNeg (F : Ambient g0 vol) : Ambient g0 vol := actualSmul C rho hr g0 hbase vol (-1) F
include hr hbase in
theorem actualNeg_field (F : Ambient g0 vol) : (actualNeg C rho hr g0 hbase vol F).field= -F.field := by
  funext p
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover p
  apply (coordinates i k p hp).injective
  have h := WPNativeBeltramiComplex.chartMap_neg F.field i k p hp (coordinates i k p hp v)
  simp only [chartMap,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] at h
  rw [actualNeg,actualSmul_geometric C rho hr g0 hbase vol (-1) F C p v]
  simpa only [Complex.neg_re,Complex.one_re,Complex.neg_im,Complex.one_im,neg_zero,
    neg_one_smul,zero_smul,add_zero,map_neg] using h.symm

include hr hbase in
theorem actualAdd_congr (F F' G G' : Ambient g0 vol)
    (hf : ∀ᵐ p ∂vol,F.field p=F'.field p) (hg : ∀ᵐ p ∂vol,G.field p=G'.field p) :
    ∀ᵐ p ∂vol,(actualAdd C rho hr g0 hbase vol F G).field p=
      (actualAdd C rho hr g0 hbase vol F' G').field p := by
  filter_upwards [hf,hg] with p hp hq
  change F.field p+G.field p=F'.field p+G'.field p
  rw [hp,hq]
include hr hbase in
theorem actualSmul_congr (a : ℂ) (F G : Ambient g0 vol) (h : ∀ᵐ p ∂vol,F.field p=G.field p) :
    ∀ᵐ p ∂vol,(actualSmul C rho hr g0 hbase vol a F).field p=
      (actualSmul C rho hr g0 hbase vol a G).field p := by
  filter_upwards [h] with p hp
  change (WPNativeBeltramiComplex.scalar MeasurableFrame.canonicalCover a p).comp (F.field p)=
    (WPNativeBeltramiComplex.scalar MeasurableFrame.canonicalCover a p).comp (G.field p)
  rw [hp]

@[instance_reducible]
def quotientGroup : AddCommGroup Q := (E).addCommGroup
local notation "G0" => quotientGroup C rho hr g0 hbase vol
@[instance_reducible]
def quotientModule : letI := G0;Module ℂ Q := by
  letI := G0
  exact (E).addEquiv.module ℂ
local notation "M0" => quotientModule C rho hr g0 hbase vol

def scalarLinear : letI := G0;letI := M0;Q ≃ₗ[ℂ] Lp ℂ 2 vol := by
  letI := G0
  letI := M0
  exact (E).addEquiv.linearEquiv ℂ
local notation "L" => scalarLinear C rho hr g0 hbase vol

include hr hbase in
theorem scalar_add (F G : Ambient g0 vol) :
    toScalar C rho hr g0 hbase vol (Quotient.mk _ (actualAdd C rho hr g0 hbase vol F G))=
      toScalar C rho hr g0 hbase vol (Quotient.mk _ F)+toScalar C rho hr g0 hbase vol (Quotient.mk _ G) := by
  change (ambient_memLp C rho hr g0 hbase vol _).toLp _=
    (ambient_memLp C rho hr g0 hbase vol F).toLp _+(ambient_memLp C rho hr g0 hbase vol G).toLp _
  apply Lp.ext
  filter_upwards [(ambient_memLp C rho hr g0 hbase vol (actualAdd C rho hr g0 hbase vol F G)).coeFn_toLp,
    (ambient_memLp C rho hr g0 hbase vol F).coeFn_toLp,(ambient_memLp C rho hr g0 hbase vol G).coeFn_toLp,
    Lp.coeFn_add ((ambient_memLp C rho hr g0 hbase vol F).toLp _) ((ambient_memLp C rho hr g0 hbase vol G).toLp _)] with p ha hf hg hs
  rw [ha,hs]
  simp only [Pi.add_apply]
  rw [hf,hg]
  change BeltramiEnergy.selected C (coefficients (F.field+G.field)) p=_
  rw [WPNativeBeltramiComplex.coefficients_add,WPHarmonicNorm.selected_add]
  rfl

include hr hbase in
theorem scalar_smul (a : ℂ) (F : Ambient g0 vol) :
    toScalar C rho hr g0 hbase vol (Quotient.mk _ (actualSmul C rho hr g0 hbase vol a F))=
      a • toScalar C rho hr g0 hbase vol (Quotient.mk _ F) := by
  change (ambient_memLp C rho hr g0 hbase vol _).toLp _=a • (ambient_memLp C rho hr g0 hbase vol F).toLp _
  apply Lp.ext
  filter_upwards [(ambient_memLp C rho hr g0 hbase vol (actualSmul C rho hr g0 hbase vol a F)).coeFn_toLp,
    (ambient_memLp C rho hr g0 hbase vol F).coeFn_toLp,
    Lp.coeFn_smul a ((ambient_memLp C rho hr g0 hbase vol F).toLp _)] with p ha hf hs
  rw [ha,hs]
  simp only [Pi.smul_apply]
  rw [hf]
  change BeltramiEnergy.selected C (coefficients (WPNativeBeltramiComplex.act _ a F.field)) p=_
  rw [WPNativeBeltramiComplex.coefficients_act,WPHarmonicNorm.selected_smul]
  rfl

include hr hbase in
theorem add_agrees (F G : Ambient g0 vol) : letI := G0;letI := M0;
    (Quotient.mk _ (actualAdd C rho hr g0 hbase vol F G) : Q)=Quotient.mk _ F+Quotient.mk _ G := by
  letI := G0
  letI := M0
  apply (L).injective
  rw [map_add]
  exact scalar_add C rho hr g0 hbase vol F G
include hr hbase in
theorem smul_agrees (a : ℂ) (F : Ambient g0 vol) : letI := G0;letI := M0;
    (Quotient.mk _ (actualSmul C rho hr g0 hbase vol a F) : Q)=a • (Quotient.mk _ F : Q) := by
  letI := G0
  letI := M0
  apply (L).injective
  rw [map_smul]
  exact scalar_smul C rho hr g0 hbase vol a F
include hr hbase in
theorem zero_agrees : letI := G0;(Quotient.mk _ (actualZero C rho hr g0 hbase vol) : Q)=0 := by
  letI := G0
  apply (E).addEquiv.injective
  rw [map_zero]
  change (ambient_memLp C rho hr g0 hbase vol _).toLp _=0
  apply Lp.ext
  filter_upwards [(ambient_memLp C rho hr g0 hbase vol (actualZero C rho hr g0 hbase vol)).coeFn_toLp,
    Lp.coeFn_zero ℂ 2 vol] with p hf hz
  rw [hf,hz]
  change BeltramiEnergy.selected C (coefficients (0:Field)) p=0
  rw [WPNativeBeltramiComplex.coefficients_zero,WPHarmonicNorm.selected_zero]
  rfl
include hr hbase in
theorem neg_agrees (F : Ambient g0 vol) : letI := G0;letI := M0;
    (Quotient.mk _ (actualNeg C rho hr g0 hbase vol F) : Q)= -(Quotient.mk _ F : Q) := by
  letI := G0
  letI := M0
  simpa only [actualNeg,neg_one_smul] using smul_agrees C rho hr g0 hbase vol (-1) F

@[instance_reducible]
def quotientNorm : NormedAddCommGroup Q := by
  letI := G0
  letI := M0
  exact NormedAddCommGroup.induced Q (Lp ℂ 2 vol) (L).toLinearMap.toAddMonoidHom (L).injective
local notation "N" => quotientNorm C rho hr g0 hbase vol
@[instance_reducible]
def quotientNormedSpace : letI := N;letI := M0;NormedSpace ℂ Q := by
  letI := N
  letI := M0
  exact NormedSpace.induced ℂ Q (Lp ℂ 2 vol) (L).toLinearMap
local notation "V0" => quotientNormedSpace C rho hr g0 hbase vol

def scalarIsometry : letI := N;letI := M0;letI := V0;Q ≃ₗᵢ[ℂ] Lp ℂ 2 vol := by
  letI := N
  letI := M0
  letI := V0
  exact { L with norm_map' := fun _ => rfl }
include hr hbase in
theorem complete : letI := N;letI := M0;letI := V0;@CompleteSpace Q (N).toUniformSpace := by
  letI := N
  letI : UniformSpace Q := (N).toUniformSpace
  letI := M0
  letI := V0
  exact (scalarIsometry C rho hr g0 hbase vol).toIsometryEquiv.completeSpace

include hr hbase in
theorem norm_sq_metric (F : Ambient g0 vol) : letI := N;
    ‖(Quotient.mk _ F : Q)‖^2=∫ p,pointNormSq F.field g0 p ∂vol := by
  letI := N
  change ‖(ambient_memLp C rho hr g0 hbase vol F).toLp _‖^2=_
  rw [WPHarmonicNorm.l2_norm_sq]
  exact integral_congr_ae (Eventually.of_forall (fun p => (pointNormSq_eq F.field F.antiI C rho hr g0 hbase p).symm))
include hr hbase in
theorem norm_metric (F : Ambient g0 vol) : letI := N;
    ‖(Quotient.mk _ F : Q)‖=Real.sqrt (∫ p,pointNormSq F.field g0 p ∂vol) := by
  letI := N
  rw [← norm_sq_metric C rho hr g0 hbase vol F,Real.sqrt_sq (norm_nonneg _)]

@[instance_reducible]
def quotientInner : letI := N;letI := M0;InnerProductSpace ℂ Q := by
  letI := N
  letI := M0
  exact InnerProductSpace.induced (L).toLinearMap
local notation "I0" => quotientInner C rho hr g0 hbase vol
include hr hbase in
theorem inner_coefficients (F G : Ambient g0 vol) : letI := N;letI := M0;letI := I0;
    inner ℂ (Quotient.mk _ F : Q) (Quotient.mk _ G : Q)=
      ∫ p,conj (BeltramiEnergy.selected C (coefficients F.field) p)*BeltramiEnergy.selected C (coefficients G.field) p ∂vol := by
  letI := N
  letI := M0
  letI := I0
  change inner ℂ ((ambient_memLp C rho hr g0 hbase vol F).toLp _) ((ambient_memLp C rho hr g0 hbase vol G).toLp _)=_
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(ambient_memLp C rho hr g0 hbase vol F).coeFn_toLp,
    (ambient_memLp C rho hr g0 hbase vol G).coeFn_toLp] with p hf hg
  rw [hf,hg,RCLike.inner_apply']
include hr hbase in
theorem inner_metric (F : Ambient g0 vol) : letI := N;letI := M0;letI := I0;
    (inner ℂ (Quotient.mk _ F : Q) (Quotient.mk _ F : Q)).re=
      ∫ p,pointNormSq F.field g0 p ∂vol := by
  letI := N
  letI := M0
  letI := I0
  change RCLike.re (inner ℂ (Quotient.mk _ F : Q) (Quotient.mk _ F : Q))=_
  rw [← norm_sq_eq_re_inner]
  exact norm_sq_metric C rho hr g0 hbase vol F

include hr hbase in
theorem scalar_cover (D : MeasurableFrame.Cover) (x : Q) :
    toScalar D rho hr g0 (WPNativeCoverTransport.metric_transfer C D rho hr g0 hbase) vol x=
      WPNativeCoverTransport.coverUnitary C D vol (toScalar C rho hr g0 hbase vol x) := by
  induction x using Quotient.inductionOn with
  | h F =>
    change (ambient_memLp D rho hr g0 (WPNativeCoverTransport.metric_transfer C D rho hr g0 hbase) vol F).toLp _=
      WPNativeCoverTransport.coverUnitary C D vol ((ambient_memLp C rho hr g0 hbase vol F).toLp _)
    apply Lp.ext
    filter_upwards [(ambient_memLp D rho hr g0 (WPNativeCoverTransport.metric_transfer C D rho hr g0 hbase) vol F).coeFn_toLp,
      (ambient_memLp C rho hr g0 hbase vol F).coeFn_toLp,
      WPNativeCoverTransport.coverUnitary_ae C D vol ((ambient_memLp C rho hr g0 hbase vol F).toLp _)] with p hd hc hu
    rw [hu,hc,hd]
    exact WPNativeCoverTransport.selected_transport C D _ (compatible F.field F.antiI) p
include hr hbase in
theorem norm_cover (D : MeasurableFrame.Cover) (x : Q) :
    @norm Q (N).toNorm x=
      @norm Q (quotientNorm D rho hr g0 (WPNativeCoverTransport.metric_transfer C D rho hr g0 hbase) vol).toNorm x := by
  induction x using Quotient.inductionOn with
  | h F =>
    exact (norm_metric C rho hr g0 hbase vol F).trans
      (norm_metric D rho hr g0 (WPNativeCoverTransport.metric_transfer C D rho hr g0 hbase) vol F).symm
include hr hbase in
theorem scalar_inner_cover (D : MeasurableFrame.Cover) (x y : Q) :
    inner ℂ (toScalar D rho hr g0 (WPNativeCoverTransport.metric_transfer C D rho hr g0 hbase) vol x)
      (toScalar D rho hr g0 (WPNativeCoverTransport.metric_transfer C D rho hr g0 hbase) vol y)=
    inner ℂ (toScalar C rho hr g0 hbase vol x) (toScalar C rho hr g0 hbase vol y) := by
  rw [scalar_cover C rho hr g0 hbase vol D x,scalar_cover C rho hr g0 hbase vol D y]
  exact (WPNativeCoverTransport.coverUnitary C D vol).inner_map_map _ _
end Metric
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
local notation "K" => WPNativeBeltramiComplex.fields rho
local notation "Q" => Quotient (fiberSetoid g0 μ0)
local notation "AN" => quotientNorm C rho hr g0 hbase μ0
local notation "AM" => quotientModule C rho hr g0 hbase μ0
local notation "AV" => quotientNormedSpace C rho hr g0 hbase μ0
local notation "AI" => quotientInner C rho hr g0 hbase μ0
local notation "AL" => scalarLinear C rho hr g0 hbase μ0
local notation "AE" => scalarIsometry C rho hr g0 hbase μ0
local notation "HN" => WPNativeBeltramiComplex.nativeNormedGroup C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
local notation "HV" => WPNativeBeltramiComplex.nativeNormedSpace C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
local notation "HE" => WPNativeHarmonicProjection.embedding C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
local notation "HT" => WPNativeHarmonicProjection.toNativeL2 C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
local notation "HP" => WPNativeHarmonicProjection.projection C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys

/-- ALL independent genuinely harmonic fields enter the independent ambient domain. -/
def nativeField (F : K) : Ambient g0 μ0 where
  field := F.val
  antiI := F.property.1
  measurable := by
    have hc := compatible F.val F.property.1
    have he := WPHarmonicTensorAdmission.local_recovery_family (coefficients F.val) rho hr hc F.property.2 hpos
    rw [← he]
    exact WPDiskHarmonicPullback.localBeltrami_measurable _ rho hm
  square_integrable := WPNativeBeltramiField.native_square_integrable F.val F.property.1 C rho hr hpos hm F.property.2
    g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys

def harmonicClass (F : K) : Q := Quotient.mk _ (nativeField C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F)
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem harmonic_scalar (F : K) : toScalar C rho hr g0 hbase μ0 (harmonicClass C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F)=HT F := by
  apply Lp.ext
  filter_upwards [(ambient_memLp C rho hr g0 hbase μ0 (nativeField C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F)).coeFn_toLp,
    WPNativeHarmonicProjection.toNativeL2_ae C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F] with p hp hq
  exact hp.trans hq.symm

def harmonicLinear : letI := AN;letI := AM;K →ₗ[ℂ] Q := by
  letI := AN
  letI := AM
  exact {
    toFun := harmonicClass C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
    map_add' := by
      intro F G
      apply (AL).injective
      rw [map_add]
      change toScalar C rho hr g0 hbase μ0 (harmonicClass C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys (F+G))=
        toScalar C rho hr g0 hbase μ0 (harmonicClass C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F)+toScalar C rho hr g0 hbase μ0 (harmonicClass C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys G)
      rw [harmonic_scalar C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys,harmonic_scalar C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys,harmonic_scalar C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys]
      exact (HT).map_add F G
    map_smul' := by
      intro a F
      apply (AL).injective
      rw [map_smul]
      change toScalar C rho hr g0 hbase μ0 (harmonicClass C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys (a • F))=a • toScalar C rho hr g0 hbase μ0 (harmonicClass C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F)
      rw [harmonic_scalar C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys,harmonic_scalar C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys]
      exact (HT).map_smul a F }

def harmonicIsometry : letI := AN;letI := AM;letI := AV;letI := HN;letI := HV;K →ₗᵢ[ℂ] Q := by
  letI := AN
  letI := AM
  letI := AV
  letI := HN
  letI := HV
  exact {
    toLinearMap := harmonicLinear C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
    norm_map' := by
      intro F
      change ‖toScalar C rho hr g0 hbase μ0 (harmonicClass C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F)‖=‖F‖
      rw [harmonic_scalar C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys]
      rfl }

/-- Intrinsic ambient projection; the harmonic carrier is never an image definition. -/
def projection : letI := AN;letI := AM;letI := AV;letI := HN;letI := HV;Q →L[ℂ] K := by
  letI := AN
  letI := AM
  letI := AV
  letI := HN
  letI := HV
  exact (HP).comp (AE).toContinuousLinearEquiv.toContinuousLinearMap
local notation "PI" => projection C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem projection_image (F : K) : letI := AN;letI := AM;letI := AV;letI := HN;letI := HV;
    PI (harmonicClass C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F)=F := by
  letI := AN
  letI := AM
  letI := AV
  letI := HN
  letI := HV
  change HP (toScalar C rho hr g0 hbase μ0 (harmonicClass C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F))=F
  rw [harmonic_scalar C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys]
  simpa only [WPNativeHarmonicProjection.embedding_apply] using WPNativeHarmonicProjection.projection_image C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem projection_norm (x : Q) : letI := AN;letI := AM;letI := AV;letI := HN;letI := HV;
    ‖PI x‖≤‖x‖ := by
  letI := AN
  letI := AM
  letI := AV
  letI := HN
  letI := HV
  change ‖HP (toScalar C rho hr g0 hbase μ0 x)‖≤‖x‖
  rw [← (AE).norm_map x]
  exact WPNativeHarmonicProjection.projection_norm C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys (toScalar C rho hr g0 hbase μ0 x)
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem projection_metric (F : Ambient g0 μ0) : letI := AN;letI := AM;letI := AV;letI := HN;letI := HV;
    Real.sqrt (wpNormSq (PI (Quotient.mk _ F)).val g0 μ0)≤Real.sqrt (∫ p,pointNormSq F.field g0 p ∂μ0) := by
  letI := AN
  letI := AM
  letI := AV
  letI := HN
  letI := HV
  rw [← WPNativeBeltramiComplex.norm_native_wp C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys,← norm_metric C rho hr g0 hbase μ0 F]
  exact projection_norm C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys (Quotient.mk _ F)
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem projection_orthogonal (x : Q) (F : K) : letI := AN;letI := AM;letI := AI;letI := HN;letI := HV;
    inner ℂ (harmonicClass C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F) (x-harmonicClass C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys (PI x))=0 := by
  letI := AN
  letI := AM
  letI := AI
  letI := HN
  letI := HV
  change inner ℂ (AL (harmonicClass C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F)) (AL (x-harmonicClass C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys (PI x)))=0
  rw [map_sub]
  change inner ℂ (toScalar C rho hr g0 hbase μ0 (harmonicClass C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F))
    (toScalar C rho hr g0 hbase μ0 x-toScalar C rho hr g0 hbase μ0 (harmonicClass C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys (PI x)))=0
  rw [harmonic_scalar C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys,harmonic_scalar C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys]
  have h := WPNativeHarmonicProjection.projection_residual C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys (toScalar C rho hr g0 hbase μ0 x)
  have hz := ((HE).toLinearMap.range.mem_orthogonal' _).mp h (HE F) ⟨F,rfl⟩
  change inner ℂ (HT F) (toScalar C rho hr g0 hbase μ0 x-HT (HP (toScalar C rho hr g0 hbase μ0 x)))=0
  simpa only [WPNativeHarmonicProjection.embedding_apply] using (inner_eq_zero_symm.mp hz)

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem projection_cover (D : MeasurableFrame.Cover) (x : Q) : letI := AN;letI := AM;letI := AV;letI := HN;letI := HV;
    projection D rho hr hpos hm g0 (WPNativeCoverTransport.metric_transfer C D rho hr g0 hbase) Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys x=PI x := by
  letI := AN
  letI := AM
  letI := AV
  letI := HN
  letI := HV
  change WPNativeHarmonicProjection.projection D rho hr hpos hm g0 (WPNativeCoverTransport.metric_transfer C D rho hr g0 hbase) Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys (toScalar D rho hr g0 (WPNativeCoverTransport.metric_transfer C D rho hr g0 hbase) μ0 x)=HP (toScalar C rho hr g0 hbase μ0 x)
  rw [scalar_cover C rho hr g0 hbase μ0 D x]
  exact WPNativeCoverTransport.projection_transport C D rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys (toScalar C rho hr g0 hbase μ0 x)
end Native
end Bolza.WPNativeAmbientHilbert

run_cmd do
  for n in [
      ``Bolza.WPNativeAmbientHilbert.square_integrable_of_memLp,
      ``Bolza.WPNativeAmbientHilbert.actualZero,
      ``Bolza.WPNativeAmbientHilbert.actualAdd,
      ``Bolza.WPNativeAmbientHilbert.actualSmul,
      ``Bolza.WPNativeAmbientHilbert.actualSmul_geometric,
      ``Bolza.WPNativeAmbientHilbert.actualNeg,
      ``Bolza.WPNativeAmbientHilbert.actualNeg_field,
      ``Bolza.WPNativeAmbientHilbert.actualAdd_congr,
      ``Bolza.WPNativeAmbientHilbert.actualSmul_congr,
      ``Bolza.WPNativeAmbientHilbert.quotientGroup,
      ``Bolza.WPNativeAmbientHilbert.quotientModule,
      ``Bolza.WPNativeAmbientHilbert.scalarLinear,
      ``Bolza.WPNativeAmbientHilbert.scalar_add,
      ``Bolza.WPNativeAmbientHilbert.scalar_smul,
      ``Bolza.WPNativeAmbientHilbert.add_agrees,
      ``Bolza.WPNativeAmbientHilbert.smul_agrees,
      ``Bolza.WPNativeAmbientHilbert.zero_agrees,
      ``Bolza.WPNativeAmbientHilbert.neg_agrees,
      ``Bolza.WPNativeAmbientHilbert.quotientNorm,
      ``Bolza.WPNativeAmbientHilbert.quotientNormedSpace,
      ``Bolza.WPNativeAmbientHilbert.scalarIsometry,
      ``Bolza.WPNativeAmbientHilbert.complete,
      ``Bolza.WPNativeAmbientHilbert.norm_sq_metric,
      ``Bolza.WPNativeAmbientHilbert.norm_metric,
      ``Bolza.WPNativeAmbientHilbert.quotientInner,
      ``Bolza.WPNativeAmbientHilbert.inner_coefficients,
      ``Bolza.WPNativeAmbientHilbert.inner_metric,
      ``Bolza.WPNativeAmbientHilbert.scalar_cover,
      ``Bolza.WPNativeAmbientHilbert.norm_cover,
      ``Bolza.WPNativeAmbientHilbert.scalar_inner_cover,
      ``Bolza.WPNativeAmbientHilbert.nativeField,
      ``Bolza.WPNativeAmbientHilbert.harmonicClass,
      ``Bolza.WPNativeAmbientHilbert.harmonic_scalar,
      ``Bolza.WPNativeAmbientHilbert.harmonicLinear,
      ``Bolza.WPNativeAmbientHilbert.harmonicIsometry,
      ``Bolza.WPNativeAmbientHilbert.projection,
      ``Bolza.WPNativeAmbientHilbert.projection_image,
      ``Bolza.WPNativeAmbientHilbert.projection_norm,
      ``Bolza.WPNativeAmbientHilbert.projection_metric,
      ``Bolza.WPNativeAmbientHilbert.projection_orthogonal,
      ``Bolza.WPNativeAmbientHilbert.projection_cover] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in value"

#print Bolza.WPNativeAmbientHilbert.square_integrable_of_memLp
#print axioms Bolza.WPNativeAmbientHilbert.square_integrable_of_memLp
#print Bolza.WPNativeAmbientHilbert.actualZero
#print axioms Bolza.WPNativeAmbientHilbert.actualZero
#print Bolza.WPNativeAmbientHilbert.actualAdd
#print axioms Bolza.WPNativeAmbientHilbert.actualAdd
#print Bolza.WPNativeAmbientHilbert.actualSmul
#print axioms Bolza.WPNativeAmbientHilbert.actualSmul
#print Bolza.WPNativeAmbientHilbert.actualSmul_geometric
#print axioms Bolza.WPNativeAmbientHilbert.actualSmul_geometric
#print Bolza.WPNativeAmbientHilbert.actualNeg
#print axioms Bolza.WPNativeAmbientHilbert.actualNeg
#print Bolza.WPNativeAmbientHilbert.actualNeg_field
#print axioms Bolza.WPNativeAmbientHilbert.actualNeg_field
#print Bolza.WPNativeAmbientHilbert.actualAdd_congr
#print axioms Bolza.WPNativeAmbientHilbert.actualAdd_congr
#print Bolza.WPNativeAmbientHilbert.actualSmul_congr
#print axioms Bolza.WPNativeAmbientHilbert.actualSmul_congr
#print Bolza.WPNativeAmbientHilbert.quotientGroup
#print axioms Bolza.WPNativeAmbientHilbert.quotientGroup
#print Bolza.WPNativeAmbientHilbert.quotientModule
#print axioms Bolza.WPNativeAmbientHilbert.quotientModule
#print Bolza.WPNativeAmbientHilbert.scalarLinear
#print axioms Bolza.WPNativeAmbientHilbert.scalarLinear
#print Bolza.WPNativeAmbientHilbert.scalar_add
#print axioms Bolza.WPNativeAmbientHilbert.scalar_add
#print Bolza.WPNativeAmbientHilbert.scalar_smul
#print axioms Bolza.WPNativeAmbientHilbert.scalar_smul
#print Bolza.WPNativeAmbientHilbert.add_agrees
#print axioms Bolza.WPNativeAmbientHilbert.add_agrees
#print Bolza.WPNativeAmbientHilbert.smul_agrees
#print axioms Bolza.WPNativeAmbientHilbert.smul_agrees
#print Bolza.WPNativeAmbientHilbert.zero_agrees
#print axioms Bolza.WPNativeAmbientHilbert.zero_agrees
#print Bolza.WPNativeAmbientHilbert.neg_agrees
#print axioms Bolza.WPNativeAmbientHilbert.neg_agrees
#print Bolza.WPNativeAmbientHilbert.quotientNorm
#print axioms Bolza.WPNativeAmbientHilbert.quotientNorm
#print Bolza.WPNativeAmbientHilbert.quotientNormedSpace
#print axioms Bolza.WPNativeAmbientHilbert.quotientNormedSpace
#print Bolza.WPNativeAmbientHilbert.scalarIsometry
#print axioms Bolza.WPNativeAmbientHilbert.scalarIsometry
#print Bolza.WPNativeAmbientHilbert.complete
#print axioms Bolza.WPNativeAmbientHilbert.complete
#print Bolza.WPNativeAmbientHilbert.norm_sq_metric
#print axioms Bolza.WPNativeAmbientHilbert.norm_sq_metric
#print Bolza.WPNativeAmbientHilbert.norm_metric
#print axioms Bolza.WPNativeAmbientHilbert.norm_metric
#print Bolza.WPNativeAmbientHilbert.quotientInner
#print axioms Bolza.WPNativeAmbientHilbert.quotientInner
#print Bolza.WPNativeAmbientHilbert.inner_coefficients
#print axioms Bolza.WPNativeAmbientHilbert.inner_coefficients
#print Bolza.WPNativeAmbientHilbert.inner_metric
#print axioms Bolza.WPNativeAmbientHilbert.inner_metric
#print Bolza.WPNativeAmbientHilbert.scalar_cover
#print axioms Bolza.WPNativeAmbientHilbert.scalar_cover
#print Bolza.WPNativeAmbientHilbert.norm_cover
#print axioms Bolza.WPNativeAmbientHilbert.norm_cover
#print Bolza.WPNativeAmbientHilbert.scalar_inner_cover
#print axioms Bolza.WPNativeAmbientHilbert.scalar_inner_cover
#print Bolza.WPNativeAmbientHilbert.nativeField
#print axioms Bolza.WPNativeAmbientHilbert.nativeField
#print Bolza.WPNativeAmbientHilbert.harmonicClass
#print axioms Bolza.WPNativeAmbientHilbert.harmonicClass
#print Bolza.WPNativeAmbientHilbert.harmonic_scalar
#print axioms Bolza.WPNativeAmbientHilbert.harmonic_scalar
#print Bolza.WPNativeAmbientHilbert.harmonicLinear
#print axioms Bolza.WPNativeAmbientHilbert.harmonicLinear
#print Bolza.WPNativeAmbientHilbert.harmonicIsometry
#print axioms Bolza.WPNativeAmbientHilbert.harmonicIsometry
#print Bolza.WPNativeAmbientHilbert.projection
#print axioms Bolza.WPNativeAmbientHilbert.projection
#print Bolza.WPNativeAmbientHilbert.projection_image
#print axioms Bolza.WPNativeAmbientHilbert.projection_image
#print Bolza.WPNativeAmbientHilbert.projection_norm
#print axioms Bolza.WPNativeAmbientHilbert.projection_norm
#print Bolza.WPNativeAmbientHilbert.projection_metric
#print axioms Bolza.WPNativeAmbientHilbert.projection_metric
#print Bolza.WPNativeAmbientHilbert.projection_orthogonal
#print axioms Bolza.WPNativeAmbientHilbert.projection_orthogonal
#print Bolza.WPNativeAmbientHilbert.projection_cover
#print axioms Bolza.WPNativeAmbientHilbert.projection_cover
