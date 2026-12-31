/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeReflectedDeckAction
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.MetricSpace.Algebra
public import Mathlib.Analysis.Normed.Operator.Basic
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace Bolza.WPNativeReflectedBanach
open Complex Set Topology Filter Bundle
open scoped Manifold ContDiff UpperHalfPlane ComplexConjugate
open GluedCurve CurveAtlas LocalConformalFrame H0ComplexRegularBundle
open WPNativeReflectedHarmonic WPNativeReflectedDeckAction WPNativeCoverOrientation
attribute [local instance] lowerTopology
attribute [local instance] WPNativeBeltramiComplex.fieldAddCommGroup
attribute [local instance] WPNativeBeltramiComplex.complexModule
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "E" => BoundedContinuousFunction Lower ℂ
local notation "U" => (Set.ofPred fun z : ℂ=>Complex.im z<0)

def liftLinear : E →ₗ[ℂ] (ℂ→ℂ) where
  toFun G z := if h : z.im<0 then G ⟨z,h⟩ else 0
  map_add' G H := by
    funext z
    by_cases hz : z.im<0
    · simp only [Pi.add_apply,dite_eq_left hz,BoundedContinuousFunction.add_apply]
    · simp [hz]
  map_smul' c G := by
    funext z
    by_cases hz : z.im<0 <;> simp [hz]

theorem lift_at (G : E) (v : Lower) : liftLinear G v.val=G v := by
  cases v with
  | mk z hz => simp [liftLinear,hz]

def recoverLinear : E →ₗ[ℂ] (ℂ→ℂ) where
  toFun G z := liftLinear G z / ((z.im^2:ℝ):ℂ)
  map_add' G H := by
    funext z
    simp only [map_add,Pi.add_apply,add_div]
  map_smul' c G := by
    funext z
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,mul_div_assoc,RingHom.id_apply]

theorem recover_at (G : E) (v : Lower) : recoverLinear G v.val=G v/((v.val.im^2:ℝ):ℂ) := by
  change liftLinear G v.val/_=_
  rw [lift_at]

theorem lift_continuousOn (G : E) : ContinuousOn (liftLinear G) U := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun v : Lower=>liftLinear G v.val)
  simpa only [lift_at] using G.continuous

theorem inverse_weight_continuousOn :
    ContinuousOn (fun z : ℂ=>((z.im^2:ℝ):ℂ)⁻¹) U := by
  have hc : Continuous (fun z : ℂ=>((z.im^2:ℝ):ℂ)) :=
    Complex.continuous_ofReal.comp (Complex.continuous_im.pow 2)
  exact hc.continuousOn.inv₀ (fun z hz=>by exact_mod_cast pow_ne_zero 2 (ne_of_lt (show z.im<0 from hz)))

theorem lift_tendsto {F : ℕ→E} {G : E} (h : Tendsto F atTop (𝓝 G)) :
    TendstoUniformly (fun n=>liftLinear (F n)) (liftLinear G) atTop := by
  have hh := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp h
  rw [Metric.tendstoUniformly_iff] at hh ⊢
  intro ε hε
  filter_upwards [hh ε hε] with n hn z
  by_cases hz : z.im<0
  · simpa only [liftLinear,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_left hz] using hn ⟨z,hz⟩
  · simp [liftLinear,hz,hε]

theorem recover_tendsto {F : ℕ→E} {G : E} (h : Tendsto F atTop (𝓝 G)) :
    TendstoLocallyUniformlyOn (fun n=>recoverLinear (F n)) (recoverLinear G) atTop U := by
  have hl := ((lift_tendsto h).tendstoUniformlyOn (s:=U)).tendstoLocallyUniformlyOn
  have hc : TendstoUniformlyOn (fun _ : ℕ=>fun z : ℂ=>((z.im^2:ℝ):ℂ)⁻¹)
      (fun z : ℂ=>((z.im^2:ℝ):ℂ)⁻¹) atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Filter.Eventually.of_forall (fun _ _ _=>by simpa using hε)
  have hh := hl.mul₀ hc.tendstoLocallyUniformlyOn (lift_continuousOn G) inverse_weight_continuousOn
  convert hh using 1 <;> (ext <;> rfl)

def holomorphic : Submodule ℂ E where
  carrier := {G | DifferentiableOn ℂ (recoverLinear G) U}
  zero_mem' := by
    change DifferentiableOn ℂ (recoverLinear (0:E)) U
    rw [map_zero]
    exact differentiableOn_const 0
  add_mem' := by
    intro G H hG hH
    change DifferentiableOn ℂ (recoverLinear (G+H)) U
    rw [map_add]
    exact hG.add hH
  smul_mem' := by
    intro c G hG
    change DifferentiableOn ℂ (recoverLinear (c • G)) U
    rw [map_smul]
    exact hG.const_smul c

theorem holomorphic_closed : IsClosed (holomorphic : Set E) := by
  apply IsSeqClosed.isClosed
  intro F G hF hG
  exact (recover_tendsto hG).differentiableOn (Filter.Eventually.of_forall hF)
    (isOpen_lt Complex.continuous_im continuous_const)

variable {κ : Type*}
def covarianceFunctional (a : κ→Lower→Lower) (d : κ→Lower→ℂ) (k : κ) (v : Lower) : E→L[ℂ]ℂ :=
  (d k v^2/(((a k v).val.im^2:ℝ):ℂ)) • BoundedContinuousFunction.evalCLM ℂ (a k v) -
    (1/((v.val.im^2:ℝ):ℂ)) • BoundedContinuousFunction.evalCLM ℂ v

def automorphic (a : κ→Lower→Lower) (d : κ→Lower→ℂ) : Submodule ℂ E :=
  ⨅ k,⨅ v,(covarianceFunctional a d k v).ker

theorem automorphic_closed (a : κ→Lower→Lower) (d : κ→Lower→ℂ) :
    IsClosed (automorphic a d : Set E) := by
  simp only [automorphic,Submodule.coe_iInf]
  apply isClosed_iInter
  intro k
  apply isClosed_iInter
  intro v
  exact (covarianceFunctional a d k v).isClosed_ker

def space (a : κ→Lower→Lower) (d : κ→Lower→ℂ) : Submodule ℂ E := holomorphic ⊓ automorphic a d

theorem space_closed (a : κ→Lower→Lower) (d : κ→Lower→ℂ) : IsClosed (space a d : Set E) :=
  holomorphic_closed.inter (automorphic_closed a d)

def spaceComplete (a : κ→Lower→Lower) (d : κ→Lower→ℂ) : CompleteSpace (space a d) := by
  letI : IsClosed (space a d : Set E) := space_closed a d
  infer_instance
attribute [local instance] spaceComplete

theorem covarianceFunctional_apply (a : κ→Lower→Lower) (d : κ→Lower→ℂ) (k : κ) (v : Lower) (G : E) :
    covarianceFunctional a d k v G = recoverLinear G (a k v).val * (d k v)^2 - recoverLinear G v.val := by
  change (d k v^2/(((a k v).val.im^2:ℝ):ℂ))*G (a k v) - (1/((v.val.im^2:ℝ):ℂ))*G v = _
  rw [recover_at,recover_at]
  ring

theorem mem_space (a : κ→Lower→Lower) (d : κ→Lower→ℂ) (G : E) :
    G∈space a d ↔ DifferentiableOn ℂ (recoverLinear G) U ∧
      ∀ k v,recoverLinear G (a k v).val*(d k v)^2=recoverLinear G v.val := by
  change (G∈holomorphic ∧ G∈automorphic a d) ↔ _
  constructor
  · rintro ⟨hh,ha⟩
    refine ⟨hh,?_⟩
    intro k v
    have h := (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp ha k) v
    change covarianceFunctional a d k v G=0 at h
    rw [covarianceFunctional_apply] at h
    exact sub_eq_zero.mp h
  · rintro ⟨hh,ha⟩
    refine ⟨hh,(Submodule.mem_iInf _).mpr (fun k=>(Submodule.mem_iInf _).mpr (fun v=>?_))⟩
    change covarianceFunctional a d k v G=0
    rw [covarianceFunctional_apply,ha k v,sub_self]

theorem weight_pos (v : Lower) : 0<v.val.im^2 := sq_pos_of_ne_zero (ne_of_lt v.property)

theorem weight_recover (G : E) (v : Lower) : v.val.im^2*‖recoverLinear G v.val‖=‖G v‖ := by
  rw [recover_at,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hy := ne_of_gt (weight_pos v)
  field_simp [ne_of_lt v.property]

theorem weighted_range_bddAbove (G : E) :
    BddAbove (Set.range (fun v : Lower=>v.val.im^2*‖recoverLinear G v.val‖)) := by
  refine ⟨‖G‖,?_⟩
  rintro _ ⟨v,rfl⟩
  change v.val.im^2*‖recoverLinear G v.val‖≤‖G‖
  rw [weight_recover]
  exact G.norm_coe_le_norm v

theorem weighted_range_nonempty (G : E) :
    (Set.range (fun v : Lower=>v.val.im^2*‖recoverLinear G v.val‖)).Nonempty := by
  exact ⟨_,⟨⟨-I,by simp⟩,rfl⟩⟩

theorem norm_eq_weighted_sup (G : E) :
    ‖G‖=sSup (Set.range (fun v : Lower=>v.val.im^2*‖recoverLinear G v.val‖)) := by
  have hb := weighted_range_bddAbove G
  have hn := weighted_range_nonempty G
  rw [BoundedContinuousFunction.norm_eq_iSup_norm]
  simp_rw [weight_recover]
  rfl

def weightedBCF (phi : Lower→ℂ) (hc : Continuous phi) (B : ℝ)
    (hb : ∀v : Lower,v.val.im^2*‖phi v‖≤B) : E :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun v : Lower=>((v.val.im^2:ℝ):ℂ)*phi v)
    ((Complex.continuous_ofReal.comp ((Complex.continuous_im.comp WPNativeReflectedDeckAction.lower_val_continuous).pow 2)).mul hc)
    B (by
      intro v
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact hb v)

theorem weightedBCF_apply (phi : Lower→ℂ) (hc : Continuous phi) (B : ℝ)
    (hb : ∀v : Lower,v.val.im^2*‖phi v‖≤B) (v : Lower) :
    weightedBCF phi hc B hb v=((v.val.im^2:ℝ):ℂ)*phi v := rfl

theorem recover_weightedBCF (phi : Lower→ℂ) (hc : Continuous phi) (B : ℝ)
    (hb : ∀v : Lower,v.val.im^2*‖phi v‖≤B) (v : Lower) :
    recoverLinear (weightedBCF phi hc B hb) v.val=phi v := by
  rw [recover_at,weightedBCF_apply]
  have hy : ((v.val.im^2:ℝ):ℂ)≠0 := by exact_mod_cast ne_of_gt (weight_pos v)
  field_simp


/-- Independent genuine holomorphy and actual reflected quadratic automorphy. -/
def reflectedSpace (Γ0 : Subgroup (ℍ≃ᵢℍ)) : Submodule ℂ E :=
  space (fun g : Γ0=>deckEquiv (g : ℍ≃ᵢℍ)) (fun g : Γ0=>mirrorDerivative (g : ℍ≃ᵢℍ))

def reflectedComplete (Γ0 : Subgroup (ℍ≃ᵢℍ)) : CompleteSpace (reflectedSpace Γ0) :=
  spaceComplete _ _
attribute [local instance] reflectedComplete

theorem reflectedSpace_closed (Γ0 : Subgroup (ℍ≃ᵢℍ)) : IsClosed (reflectedSpace Γ0 : Set E) :=
  space_closed _ _

theorem mem_reflectedSpace (Γ0 : Subgroup (ℍ≃ᵢℍ)) (G : E) :
    G∈reflectedSpace Γ0 ↔ DifferentiableOn ℂ (recoverLinear G) U ∧
      ∀ (g : Γ0) (v : Lower),recoverLinear G (deckEquiv (g : ℍ≃ᵢℍ) v).val*
        (mirrorDerivative (g : ℍ≃ᵢℍ) v)^2=recoverLinear G v.val :=
  mem_space _ _ G

theorem reflected_norm (Γ0 : Subgroup (ℍ≃ᵢℍ)) (G : reflectedSpace Γ0) :
    ‖G‖=sSup (Set.range (fun v : Lower=>v.val.im^2*‖recoverLinear G.val v.val‖)) :=
  norm_eq_weighted_sup G.val

section NativeBound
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
local notation "HN" => WPNativeBeltramiComplex.nativeNormedGroup C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
variable (zbase : ℍ) (hpositive : globalSign pr0 zbase=1)
local notation "HV" => WPNativeBeltramiComplex.nativeNormedSpace C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
local notation "K" => WPNativeBeltramiComplex.fields rho
local notation "WP" F => LocalMaximalityWPNorm.wpNorm μ0 (WPNativeLInfinityProjection.output C rho F)


include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem native_lower_continuous (F : K) : Continuous (fun v : Lower=>reflectedExpression rho hr pr0 F v.val) :=
  (actual_reflected_holomorphic pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive F).continuousOn.comp_continuous
    WPNativeReflectedDeckAction.lower_val_continuous (fun v : Lower=>v.property)

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
def fieldBCF (F : K) : E :=
  weightedBCF (fun v : Lower=>reflectedExpression rho hr pr0 F v.val)
    (native_lower_continuous C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F)
    ((1/2:ℝ)*LocalMaximalityWPNorm.evaluationConstant sys*WP F)
    (actual_pointwise_bound C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F)
local notation "GB" => fieldBCF C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem fieldBCF_apply (F : K) (v : Lower) : GB F v=((v.val.im^2:ℝ):ℂ)*reflectedExpression rho hr pr0 F v.val := rfl

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem fieldBCF_recover (F : K) (v : Lower) : recoverLinear (GB F) v.val=reflectedExpression rho hr pr0 F v.val :=
  recover_weightedBCF _ _ _ _ v

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem fieldBCF_mem (F : K) : GB F∈reflectedSpace Γ0 := by
  rw [mem_reflectedSpace]
  constructor
  · apply (actual_reflected_holomorphic pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive F).congr
    intro z hz
    exact (fieldBCF_recover C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F ⟨z,hz⟩)
  · intro g v
    rw [fieldBCF_recover,fieldBCF_recover]
    exact actual_reflected_covariance pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive F g v

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
def fieldLinear : letI := HN;letI := HV;K→ₗ[ℂ] reflectedSpace Γ0 := by
  letI := HN
  letI := HV
  exact {
    toFun F := ⟨GB F,fieldBCF_mem C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F⟩
    map_add' := by
      intro F G
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro v
      change GB (F+G) v=(GB F+GB G) v
      rw [BoundedContinuousFunction.add_apply,fieldBCF_apply,fieldBCF_apply,fieldBCF_apply,
        reflected_add pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive]
      ring
    map_smul' := by
      intro c F
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro v
      change GB (c • F) v=(c • GB F) v
      rw [smul_apply,fieldBCF_apply,fieldBCF_apply,
        reflected_smul pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive]
      change _=c*_
      ring }
local notation "FL" => fieldLinear C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem fieldLinear_bound (F : K) : letI := HN;letI := HV;
    ‖FL F‖≤((1/2:ℝ)*LocalMaximalityWPNorm.evaluationConstant sys)*‖F‖ := by
  letI := HN
  letI := HV
  change ‖GB F‖≤_
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (norm_nonneg F))).mpr
  intro v
  rw [fieldBCF_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact actual_native_norm_bound C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F v

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
def inclusion : letI := HN;letI := HV;K→L[ℂ] reflectedSpace Γ0 := by
  letI := HN
  letI := HV
  exact (FL).mkContinuous ((1/2:ℝ)*LocalMaximalityWPNorm.evaluationConstant sys)
    (fieldLinear_bound C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive)
local notation "J" => inclusion C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem inclusion_recover (F : K) (v : Lower) : letI := HN;letI := HV;
    recoverLinear (J F).val v.val=reflectedExpression rho hr pr0 F v.val := by
  letI := HN
  letI := HV
  exact fieldBCF_recover C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F v

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem inclusion_bound (F : K) : letI := HN;letI := HV;
    ‖J F‖≤((1/2:ℝ)*LocalMaximalityWPNorm.evaluationConstant sys)*‖F‖ := by
  letI := HN
  letI := HV
  exact fieldLinear_bound C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem inclusion_opNorm : letI := HN;letI := HV;
    ‖J‖≤(1/2:ℝ)*LocalMaximalityWPNorm.evaluationConstant sys := by
  letI := HN
  letI := HV
  exact LinearMap.mkContinuous_norm_le FL (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (fieldLinear_bound C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive)
end NativeBound
end Bolza.WPNativeReflectedBanach

run_cmd do
  for n in [
      ``Bolza.WPNativeReflectedBanach.liftLinear,
      ``Bolza.WPNativeReflectedBanach.lift_at,
      ``Bolza.WPNativeReflectedBanach.recoverLinear,
      ``Bolza.WPNativeReflectedBanach.recover_at,
      ``Bolza.WPNativeReflectedBanach.lift_continuousOn,
      ``Bolza.WPNativeReflectedBanach.inverse_weight_continuousOn,
      ``Bolza.WPNativeReflectedBanach.lift_tendsto,
      ``Bolza.WPNativeReflectedBanach.recover_tendsto,
      ``Bolza.WPNativeReflectedBanach.holomorphic,
      ``Bolza.WPNativeReflectedBanach.holomorphic_closed,
      ``Bolza.WPNativeReflectedBanach.covarianceFunctional,
      ``Bolza.WPNativeReflectedBanach.automorphic,
      ``Bolza.WPNativeReflectedBanach.automorphic_closed,
      ``Bolza.WPNativeReflectedBanach.space,
      ``Bolza.WPNativeReflectedBanach.space_closed,
      ``Bolza.WPNativeReflectedBanach.spaceComplete,
      ``Bolza.WPNativeReflectedBanach.covarianceFunctional_apply,
      ``Bolza.WPNativeReflectedBanach.mem_space,
      ``Bolza.WPNativeReflectedBanach.weight_pos,
      ``Bolza.WPNativeReflectedBanach.weight_recover,
      ``Bolza.WPNativeReflectedBanach.weighted_range_bddAbove,
      ``Bolza.WPNativeReflectedBanach.weighted_range_nonempty,
      ``Bolza.WPNativeReflectedBanach.norm_eq_weighted_sup,
      ``Bolza.WPNativeReflectedBanach.weightedBCF,
      ``Bolza.WPNativeReflectedBanach.weightedBCF_apply,
      ``Bolza.WPNativeReflectedBanach.recover_weightedBCF,
      ``Bolza.WPNativeReflectedBanach.reflectedSpace,
      ``Bolza.WPNativeReflectedBanach.reflectedComplete,
      ``Bolza.WPNativeReflectedBanach.reflectedSpace_closed,
      ``Bolza.WPNativeReflectedBanach.mem_reflectedSpace,
      ``Bolza.WPNativeReflectedBanach.reflected_norm,
      ``Bolza.WPNativeReflectedBanach.native_lower_continuous,
      ``Bolza.WPNativeReflectedBanach.fieldBCF,
      ``Bolza.WPNativeReflectedBanach.fieldBCF_apply,
      ``Bolza.WPNativeReflectedBanach.fieldBCF_recover,
      ``Bolza.WPNativeReflectedBanach.fieldBCF_mem,
      ``Bolza.WPNativeReflectedBanach.fieldLinear,
      ``Bolza.WPNativeReflectedBanach.fieldLinear_bound,
      ``Bolza.WPNativeReflectedBanach.inclusion,
      ``Bolza.WPNativeReflectedBanach.inclusion_recover,
      ``Bolza.WPNativeReflectedBanach.inclusion_bound,
      ``Bolza.WPNativeReflectedBanach.inclusion_opNorm] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print Bolza.WPNativeReflectedBanach.liftLinear
#print axioms Bolza.WPNativeReflectedBanach.liftLinear
#print Bolza.WPNativeReflectedBanach.lift_at
#print axioms Bolza.WPNativeReflectedBanach.lift_at
#print Bolza.WPNativeReflectedBanach.recoverLinear
#print axioms Bolza.WPNativeReflectedBanach.recoverLinear
#print Bolza.WPNativeReflectedBanach.recover_at
#print axioms Bolza.WPNativeReflectedBanach.recover_at
#print Bolza.WPNativeReflectedBanach.lift_continuousOn
#print axioms Bolza.WPNativeReflectedBanach.lift_continuousOn
#print Bolza.WPNativeReflectedBanach.inverse_weight_continuousOn
#print axioms Bolza.WPNativeReflectedBanach.inverse_weight_continuousOn
#print Bolza.WPNativeReflectedBanach.lift_tendsto
#print axioms Bolza.WPNativeReflectedBanach.lift_tendsto
#print Bolza.WPNativeReflectedBanach.recover_tendsto
#print axioms Bolza.WPNativeReflectedBanach.recover_tendsto
#print Bolza.WPNativeReflectedBanach.holomorphic
#print axioms Bolza.WPNativeReflectedBanach.holomorphic
#print Bolza.WPNativeReflectedBanach.holomorphic_closed
#print axioms Bolza.WPNativeReflectedBanach.holomorphic_closed
#print Bolza.WPNativeReflectedBanach.covarianceFunctional
#print axioms Bolza.WPNativeReflectedBanach.covarianceFunctional
#print Bolza.WPNativeReflectedBanach.automorphic
#print axioms Bolza.WPNativeReflectedBanach.automorphic
#print Bolza.WPNativeReflectedBanach.automorphic_closed
#print axioms Bolza.WPNativeReflectedBanach.automorphic_closed
#print Bolza.WPNativeReflectedBanach.space
#print axioms Bolza.WPNativeReflectedBanach.space
#print Bolza.WPNativeReflectedBanach.space_closed
#print axioms Bolza.WPNativeReflectedBanach.space_closed
#print Bolza.WPNativeReflectedBanach.spaceComplete
#print axioms Bolza.WPNativeReflectedBanach.spaceComplete
#print Bolza.WPNativeReflectedBanach.covarianceFunctional_apply
#print axioms Bolza.WPNativeReflectedBanach.covarianceFunctional_apply
#print Bolza.WPNativeReflectedBanach.mem_space
#print axioms Bolza.WPNativeReflectedBanach.mem_space
#print Bolza.WPNativeReflectedBanach.weight_pos
#print axioms Bolza.WPNativeReflectedBanach.weight_pos
#print Bolza.WPNativeReflectedBanach.weight_recover
#print axioms Bolza.WPNativeReflectedBanach.weight_recover
#print Bolza.WPNativeReflectedBanach.weighted_range_bddAbove
#print axioms Bolza.WPNativeReflectedBanach.weighted_range_bddAbove
#print Bolza.WPNativeReflectedBanach.weighted_range_nonempty
#print axioms Bolza.WPNativeReflectedBanach.weighted_range_nonempty
#print Bolza.WPNativeReflectedBanach.norm_eq_weighted_sup
#print axioms Bolza.WPNativeReflectedBanach.norm_eq_weighted_sup
#print Bolza.WPNativeReflectedBanach.weightedBCF
#print axioms Bolza.WPNativeReflectedBanach.weightedBCF
#print Bolza.WPNativeReflectedBanach.weightedBCF_apply
#print axioms Bolza.WPNativeReflectedBanach.weightedBCF_apply
#print Bolza.WPNativeReflectedBanach.recover_weightedBCF
#print axioms Bolza.WPNativeReflectedBanach.recover_weightedBCF
#print Bolza.WPNativeReflectedBanach.reflectedSpace
#print axioms Bolza.WPNativeReflectedBanach.reflectedSpace
#print Bolza.WPNativeReflectedBanach.reflectedComplete
#print axioms Bolza.WPNativeReflectedBanach.reflectedComplete
#print Bolza.WPNativeReflectedBanach.reflectedSpace_closed
#print axioms Bolza.WPNativeReflectedBanach.reflectedSpace_closed
#print Bolza.WPNativeReflectedBanach.mem_reflectedSpace
#print axioms Bolza.WPNativeReflectedBanach.mem_reflectedSpace
#print Bolza.WPNativeReflectedBanach.reflected_norm
#print axioms Bolza.WPNativeReflectedBanach.reflected_norm
#print Bolza.WPNativeReflectedBanach.native_lower_continuous
#print axioms Bolza.WPNativeReflectedBanach.native_lower_continuous
#print Bolza.WPNativeReflectedBanach.fieldBCF
#print axioms Bolza.WPNativeReflectedBanach.fieldBCF
#print Bolza.WPNativeReflectedBanach.fieldBCF_apply
#print axioms Bolza.WPNativeReflectedBanach.fieldBCF_apply
#print Bolza.WPNativeReflectedBanach.fieldBCF_recover
#print axioms Bolza.WPNativeReflectedBanach.fieldBCF_recover
#print Bolza.WPNativeReflectedBanach.fieldBCF_mem
#print axioms Bolza.WPNativeReflectedBanach.fieldBCF_mem
#print Bolza.WPNativeReflectedBanach.fieldLinear
#print axioms Bolza.WPNativeReflectedBanach.fieldLinear
#print Bolza.WPNativeReflectedBanach.fieldLinear_bound
#print axioms Bolza.WPNativeReflectedBanach.fieldLinear_bound
#print Bolza.WPNativeReflectedBanach.inclusion
#print axioms Bolza.WPNativeReflectedBanach.inclusion
#print Bolza.WPNativeReflectedBanach.inclusion_recover
#print axioms Bolza.WPNativeReflectedBanach.inclusion_recover
#print Bolza.WPNativeReflectedBanach.inclusion_bound
#print axioms Bolza.WPNativeReflectedBanach.inclusion_bound
#print Bolza.WPNativeReflectedBanach.inclusion_opNorm
#print axioms Bolza.WPNativeReflectedBanach.inclusion_opNorm
