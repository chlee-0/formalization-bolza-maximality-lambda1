/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPHarmonicTensorAdmission
public import Bolza.H0RegularSectionBasis
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Normed.Module.FiniteDimension
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Bolza.WPHarmonicNorm
open Complex Metric Set Topology Filter Bundle MeasureTheory
open scoped ContDiff Manifold ComplexConjugate UpperHalfPlane ENNReal RealInnerProductSpace
open GluedCurve CurveAtlas H0ComplexRegularBundle H0QuadraticSectionsPrepared
open WPHarmonicTensorAdmission
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)

attribute [local instance] H0PrimitiveLinearEquivalence.canonicalCotAdd

abbrev LocalFamily :=
  ∀ (i : Bool) (k : Kind), FrameRegularity.Patch i k → ℂ

variable (C : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
    (μ : Measure Space)

theorem selected_zero : BeltramiEnergy.selected C (0 : LocalFamily)=0 := by
  funext p
  obtain ⟨j,hj⟩ := C.mem_cell p
  rw [BeltramiEnergy.selected_of_mem C _ hj]
  rfl

theorem selected_add (f g : LocalFamily) :
    BeltramiEnergy.selected C (f+g)=BeltramiEnergy.selected C f+BeltramiEnergy.selected C g := by
  funext p
  change BeltramiEnergy.selected C (f+g) p=BeltramiEnergy.selected C f p+BeltramiEnergy.selected C g p
  obtain ⟨j,hj⟩ := C.mem_cell p
  rw [BeltramiEnergy.selected_of_mem C _ hj,BeltramiEnergy.selected_of_mem C _ hj,
    BeltramiEnergy.selected_of_mem C _ hj]
  rfl

theorem selected_smul (a : ℂ) (f : LocalFamily) :
    BeltramiEnergy.selected C (a • f)=a • BeltramiEnergy.selected C f := by
  funext p
  change BeltramiEnergy.selected C (a • f) p=a*BeltramiEnergy.selected C f p
  obtain ⟨j,hj⟩ := C.mem_cell p
  rw [BeltramiEnergy.selected_of_mem C _ hj,BeltramiEnergy.selected_of_mem C _ hj]
  rfl

theorem compatible_add {f g : LocalFamily} (hf : BeltramiEnergy.Compatible f)
    (hg : BeltramiEnergy.Compatible g) : BeltramiEnergy.Compatible (f+g) := by
  intro i j k l p hp hq
  change f j l ⟨p,hq⟩+g j l ⟨p,hq⟩=(f i k ⟨p,hp⟩+g i k ⟨p,hp⟩)*_
  rw [hf i j k l p hp hq,hg i j k l p hp hq,add_mul]

theorem compatible_smul (a : ℂ) {f : LocalFamily} (hf : BeltramiEnergy.Compatible f) :
    BeltramiEnergy.Compatible (a • f) := by
  intro i j k l p hp hq
  change a*f j l ⟨p,hq⟩=(a*f i k ⟨p,hp⟩)*_
  rw [hf i j k l p hp hq,mul_assoc]

theorem harmonic_add {f g : LocalFamily} (hf : Harmonic f rho) (hg : Harmonic g rho) :
    Harmonic (f+g) rho := by
  intro i k
  apply ((hf i k).add (hg i k)).congr
  intro w hw
  have ht : w∈parameters k := hw
  simp [H0QuadraticSectionsPrepared.extend,parameterCoefficients,localQuadratic,ht,map_add,mul_add]

theorem harmonic_smul (a : ℂ) {f : LocalFamily} (hf : Harmonic f rho) :
    Harmonic (a • f) rho := by
  intro i k
  apply ((hf i k).const_mul (conj a)).congr
  intro w hw
  have ht : w∈parameters k := hw
  simp [H0QuadraticSectionsPrepared.extend,parameterCoefficients,localQuadratic,ht,map_mul,
    mul_comm,mul_left_comm,mul_assoc]

/-- Independent local conditions and some finite AE bound; not an image or fixed-radius ball. -/
def boundedHarmonics : Submodule ℂ LocalFamily where
  carrier := {f | BeltramiEnergy.Compatible f ∧ Harmonic f rho ∧
    ∃ k : ℝ,0≤k ∧ ∀ᵐ p ∂μ,‖BeltramiEnergy.selected C f p‖≤k}
  zero_mem' := by
    refine ⟨?_,zero_harmonic rho,0,le_rfl,?_⟩
    · intro i j k l p hp hq
      simp
    · rw [selected_zero]
      exact ae_of_all _ (fun _ => by simp)
  add_mem' := by
    intro f g hf hg
    obtain ⟨kf,hkf,hbf⟩ := hf.2.2
    obtain ⟨kg,hkg,hbg⟩ := hg.2.2
    refine ⟨compatible_add hf.1 hg.1,harmonic_add rho hf.2.1 hg.2.1,kf+kg,add_nonneg hkf hkg,?_⟩
    rw [selected_add]
    filter_upwards [hbf,hbg] with p hp hq
    exact (norm_add_le _ _).trans (add_le_add hp hq)
  smul_mem' := by
    intro a f hf
    obtain ⟨k,hk,hb⟩ := hf.2.2
    refine ⟨compatible_smul a hf.1,harmonic_smul rho a hf.2.1,‖a‖*k,mul_nonneg (norm_nonneg _) hk,?_⟩
    rw [selected_smul]
    filter_upwards [hb] with p hp
    exact (norm_smul a _).le.trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))

theorem bounded_iff (f : LocalFamily) : f∈boundedHarmonics C rho μ ↔
    BeltramiEnergy.Compatible f ∧ Harmonic f rho ∧
      ∃ k : ℝ,0≤k ∧ ∀ᵐ p ∂μ,‖BeltramiEnergy.selected C f p‖≤k := Iff.rfl

variable (hr : FrameChange.Compatible rho) (hpos : ∀ i k p,0<rho i k p)

def tensor (f : boundedHarmonics C rho μ) : RegularTensorSection :=
  regularTensor f.val rho hr f.property.1 f.property.2.1

include hpos in
theorem tensor_recovery (f : boundedHarmonics C rho μ) :
    WPDiskHarmonicPullback.localBeltrami (tensor C rho μ hr f) rho=f.val :=
  local_recovery_family f.val rho hr f.property.1 f.property.2.1 hpos

theorem quadratic_add (f g : boundedHarmonics C rho μ) :
    quadraticSection (f+g).val rho hr (f+g).property.1 (f+g).property.2.1=
      quadraticSection f.val rho hr f.property.1 f.property.2.1+
        quadraticSection g.val rho hr g.property.1 g.property.2.1 := by
  apply H0PrimitiveCompleteness.first_copy_ext
  intro k w hw
  rw [H0PrimitiveLinear.eval_add]
  simp [eval,H0QuadraticSectionsPrepared.extend,quadraticSection,parameterCoefficients,
    localQuadratic,hw,map_add,mul_add]

theorem quadratic_real_smul (a : ℝ) (f : boundedHarmonics C rho μ) :
    quadraticSection (a • f).val rho hr (a • f).property.1 (a • f).property.2.1=
      (a:ℂ) • quadraticSection f.val rho hr f.property.1 f.property.2.1 := by
  apply H0PrimitiveCompleteness.first_copy_ext
  intro k w hw
  rw [H0PrimitiveLinear.eval_smul]
  simp [eval,H0QuadraticSectionsPrepared.extend,quadraticSection,parameterCoefficients,
    localQuadratic,hw,RCLike.real_smul_eq_coe_mul,map_mul,mul_comm,mul_left_comm,mul_assoc]

def tensorLinear : boundedHarmonics C rho μ →ₗ[ℝ] RegularTensorSection where
  toFun := tensor C rho μ hr
  map_add' := by
    intro f g
    unfold tensor regularTensor
    rw [quadratic_add C rho μ hr]
    exact H0PrimitiveLinearEquivalence.toRegularSection_add _ _
  map_smul' := by
    intro a f
    unfold tensor regularTensor
    rw [quadratic_real_smul C rho μ hr,H0PrimitiveLinearEquivalence.toRegularSection_smul]
    rfl

include hpos in
theorem tensorLinear_injective : Function.Injective (tensorLinear C rho μ hr) := by
  intro f g h
  apply Subtype.ext
  have H := congrArg (fun s => WPDiskHarmonicPullback.localBeltrami s rho) h
  exact (tensor_recovery C rho μ hr hpos f).symm.trans
    (H.trans (tensor_recovery C rho μ hr hpos g))

def coordinatesReal : boundedHarmonics C rho μ →ₗ[ℝ] (Fin 3 → ℂ) :=
  (H0RegularSectionBasis.coordinates.toLinearMap.restrictScalars ℝ).comp (tensorLinear C rho μ hr)

include hpos in
theorem coordinatesReal_injective : Function.Injective (coordinatesReal C rho μ hr) :=
  H0RegularSectionBasis.coordinates.injective.comp (tensorLinear_injective C rho μ hr hpos)

include hr hpos in
theorem finite_real : FiniteDimensional ℝ (boundedHarmonics C rho μ) :=
  FiniteDimensional.of_injective (coordinatesReal C rho μ hr) (coordinatesReal_injective C rho μ hr hpos)

/-- Actual L2 norm identity, not a norm transported from tensor coordinates. -/
theorem l2_norm_sq {X : Type*} [MeasurableSpace X] (m : Measure X) (f : X → ℂ)
    (hf : MemLp f 2 m) : ‖hf.toLp f‖^2=∫ x,‖f x‖^2 ∂m := by
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]
  exact integral_congr_ae (hf.coeFn_toLp.mono (fun x hx => by
    change ‖(hf.toLp f) x‖^2=‖f x‖^2
    rw [hx]))

section Native
variable (hm : ∀ i k,Measurable (rho i k))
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
local notation "μ0" => LocalMaximalityCurveDensityTransport.sourceVolume g0 Γ0 h0 e0
local notation "H" => boundedHarmonics C rho μ0

include hr hpos hm ep0 sm0 hg0 in
theorem native_memLp (f : H) : MemLp (BeltramiEnergy.selected C f.val) 2 μ0 := by
  letI := LocalMaximalityWPNorm.native_finite g0 Γ0 h0 pr0 e0 ep0 sm0 hg0
  obtain ⟨k,hk,hb⟩ := f.property.2.2
  exact MemLp.of_bound
    (WPHarmonicTensorAdmission.selected_measurable f.val rho C hr f.property.1
      f.property.2.1 hpos hm).aestronglyMeasurable k hb

/-- The linear map sends an actual selected function to its native L2 class. -/
def toNativeL2 : H →ₗ[ℂ] Lp ℂ 2 μ0 where
  toFun f := (native_memLp C rho hr hpos hm g0 Γ0 h0 pr0 e0 ep0 sm0 hg0 f).toLp
    (BeltramiEnergy.selected C f.val)
  map_add' := by
    intro f g
    simp only [Submodule.coe_add,selected_add]
    exact MemLp.toLp_add _ _
  map_smul' := by
    intro a f
    simp only [Submodule.coe_smul,selected_smul]
    exact MemLp.toLp_const_smul _ _

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem native_ae_zero (f : H) (hz : BeltramiEnergy.selected C f.val=ᵐ[μ0] 0) : f=0 := by
  have hi : LocalMaximalityWPNorm.wpNormSq μ0 (BeltramiEnergy.selected C f.val)=0 := by
    unfold LocalMaximalityWPNorm.wpNormSq
    calc
      (∫ p,‖BeltramiEnergy.selected C f.val p‖^2 ∂μ0)=(∫ _p, (0:ℝ) ∂μ0) := by
        apply integral_congr_ae
        filter_upwards [hz] with p hp
        simp [hp]
      _=0 := by simp
  obtain ⟨k,hk,hb⟩ := f.property.2.2
  have hev := WPHarmonicTensorAdmission.native_evaluation (mu := f.val) (rho := rho) (C := C)
    (hr := hr) (hc := f.property.1) (hh := f.property.2.1) (hpos := hpos) (hm := hm)
    (g0 := g0) (hbase := hbase) (Γ0 := Γ0) (h0 := h0) (ha0 := ha0) (pr0 := pr0)
    (e0 := e0) (ep0 := ep0) (sm0 := sm0) (hg0 := hg0) (sys := sys)
    (hsys0 := hsys0) (hsys := hsys) hk hb
  have hM := LocalMaximalityWPNorm.evaluationMass_pos hsys0
  have hzero : ∀ p,‖BeltramiEnergy.selected C f.val p‖=0 := by
    intro p
    have hp := hev p
    rw [hi] at hp
    have hs : ‖BeltramiEnergy.selected C f.val p‖^2≤0/LocalMaximalityWPNorm.evaluationMass sys :=
      (le_div_iff₀ hM).mpr hp
    have hz : ‖BeltramiEnergy.selected C f.val p‖^2≤0 := by simpa using hs
    exact sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _))
  apply Subtype.ext
  funext i l p
  change f.val i l p=0
  apply norm_eq_zero.mp
  rw [← BeltramiEnergy.selected_norm_in_chart C f.val f.property.1 i l p.val p.property]
  exact hzero p.val

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem toNativeL2_injective : Function.Injective (toNativeL2 C rho hr hpos hm g0 Γ0 h0 pr0 e0 ep0 sm0 hg0) := by
  intro f g h
  apply sub_eq_zero.mp
  apply native_ae_zero C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
  have hsub : toNativeL2 C rho hr hpos hm g0 Γ0 h0 pr0 e0 ep0 sm0 hg0 (f-g)=0 := by
    rw [map_sub,h,sub_self]
  have hAE := (native_memLp C rho hr hpos hm g0 Γ0 h0 pr0 e0 ep0 sm0 hg0 (f-g)).coeFn_toLp
  change (fun p => (toNativeL2 C rho hr hpos hm g0 Γ0 h0 pr0 e0 ep0 sm0 hg0 (f-g)) p)=ᵐ[μ0]
    BeltramiEnergy.selected C (f-g).val at hAE
  rw [hsub] at hAE
  exact hAE.symm.trans (Lp.coeFn_zero ℂ 2 μ0)

/-- A named structure value, installed explicitly so geometry is never inferred as a hidden class. -/
@[instance_reducible]
def nativeNormedGroup : NormedAddCommGroup H :=
  NormedAddCommGroup.induced H (Lp ℂ 2 μ0) (toNativeL2 C rho hr hpos hm g0 Γ0 h0 pr0 e0 ep0 sm0 hg0)
    (toNativeL2_injective C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys)

local notation "N" => nativeNormedGroup C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys

@[instance_reducible]
def nativeNormedSpace : letI := N; NormedSpace ℂ H :=
  NormedSpace.induced ℂ H (Lp ℂ 2 μ0) (toNativeL2 C rho hr hpos hm g0 Γ0 h0 pr0 e0 ep0 sm0 hg0)

local notation "V" => nativeNormedSpace C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem norm_native_wp (f : H) : letI := N;
    ‖f‖=LocalMaximalityWPNorm.wpNorm μ0 (BeltramiEnergy.selected C f.val) := by
  letI := N
  change ‖toNativeL2 C rho hr hpos hm g0 Γ0 h0 pr0 e0 ep0 sm0 hg0 f‖=_
  unfold toNativeL2
  rw [LocalMaximalityWPNorm.wpNorm,LocalMaximalityWPNorm.wpNormSq,
    ← l2_norm_sq μ0 _ (native_memLp C rho hr hpos hm g0 Γ0 h0 pr0 e0 ep0 sm0 hg0 f),
    Real.sqrt_sq (norm_nonneg _)] <;> rfl

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem native_complete : letI := N;letI := V;
    @CompleteSpace H ((N).toUniformSpace) := by
  letI := N
  letI : UniformSpace H := (N).toUniformSpace
  letI := V
  letI := NormedSpace.restrictScalars ℝ ℂ H
  letI := finite_real C rho μ0 hr hpos
  exact FiniteDimensional.completeSpace ℝ H

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem native_evaluation_norm (f : H) (p : Space) : letI := N;
    ‖BeltramiEnergy.selected C f.val p‖^2*LocalMaximalityWPNorm.evaluationMass sys≤‖f‖^2 := by
  letI := N
  obtain ⟨k,hk,hb⟩ := f.property.2.2
  have h := WPHarmonicTensorAdmission.native_evaluation (mu := f.val) (rho := rho) (C := C)
    (hr := hr) (hc := f.property.1) (hh := f.property.2.1) (hpos := hpos) (hm := hm)
    (g0 := g0) (hbase := hbase) (Γ0 := Γ0) (h0 := h0) (ha0 := ha0) (pr0 := pr0)
    (e0 := e0) (ep0 := ep0) (sm0 := sm0) (hg0 := hg0) (sys := sys)
    (hsys0 := hsys0) (hsys := hsys) hk hb p
  rw [norm_native_wp C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys f,
    LocalMaximalityWPNorm.wpNorm,Real.sq_sqrt (LocalMaximalityWPNorm.wpNormSq_nonneg μ0 _)]
  exact h
end Native
end Bolza.WPHarmonicNorm

run_cmd do
  for n in [
      ``Bolza.WPHarmonicNorm.LocalFamily,
      ``Bolza.WPHarmonicNorm.selected_zero,
      ``Bolza.WPHarmonicNorm.selected_add,
      ``Bolza.WPHarmonicNorm.selected_smul,
      ``Bolza.WPHarmonicNorm.compatible_add,
      ``Bolza.WPHarmonicNorm.compatible_smul,
      ``Bolza.WPHarmonicNorm.harmonic_add,
      ``Bolza.WPHarmonicNorm.harmonic_smul,
      ``Bolza.WPHarmonicNorm.boundedHarmonics,
      ``Bolza.WPHarmonicNorm.bounded_iff,
      ``Bolza.WPHarmonicNorm.tensor,
      ``Bolza.WPHarmonicNorm.tensor_recovery,
      ``Bolza.WPHarmonicNorm.quadratic_add,
      ``Bolza.WPHarmonicNorm.quadratic_real_smul,
      ``Bolza.WPHarmonicNorm.tensorLinear,
      ``Bolza.WPHarmonicNorm.tensorLinear_injective,
      ``Bolza.WPHarmonicNorm.coordinatesReal,
      ``Bolza.WPHarmonicNorm.coordinatesReal_injective,
      ``Bolza.WPHarmonicNorm.finite_real,
      ``Bolza.WPHarmonicNorm.l2_norm_sq,
      ``Bolza.WPHarmonicNorm.native_memLp,
      ``Bolza.WPHarmonicNorm.toNativeL2,
      ``Bolza.WPHarmonicNorm.native_ae_zero,
      ``Bolza.WPHarmonicNorm.toNativeL2_injective,
      ``Bolza.WPHarmonicNorm.nativeNormedGroup,
      ``Bolza.WPHarmonicNorm.nativeNormedSpace,
      ``Bolza.WPHarmonicNorm.norm_native_wp,
      ``Bolza.WPHarmonicNorm.native_complete,
      ``Bolza.WPHarmonicNorm.native_evaluation_norm] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in value"

#print Bolza.WPHarmonicNorm.LocalFamily
#print axioms Bolza.WPHarmonicNorm.LocalFamily
#print Bolza.WPHarmonicNorm.selected_zero
#print axioms Bolza.WPHarmonicNorm.selected_zero
#print Bolza.WPHarmonicNorm.selected_add
#print axioms Bolza.WPHarmonicNorm.selected_add
#print Bolza.WPHarmonicNorm.selected_smul
#print axioms Bolza.WPHarmonicNorm.selected_smul
#print Bolza.WPHarmonicNorm.compatible_add
#print axioms Bolza.WPHarmonicNorm.compatible_add
#print Bolza.WPHarmonicNorm.compatible_smul
#print axioms Bolza.WPHarmonicNorm.compatible_smul
#print Bolza.WPHarmonicNorm.harmonic_add
#print axioms Bolza.WPHarmonicNorm.harmonic_add
#print Bolza.WPHarmonicNorm.harmonic_smul
#print axioms Bolza.WPHarmonicNorm.harmonic_smul
#print Bolza.WPHarmonicNorm.boundedHarmonics
#print axioms Bolza.WPHarmonicNorm.boundedHarmonics
#print Bolza.WPHarmonicNorm.bounded_iff
#print axioms Bolza.WPHarmonicNorm.bounded_iff
#print Bolza.WPHarmonicNorm.tensor
#print axioms Bolza.WPHarmonicNorm.tensor
#print Bolza.WPHarmonicNorm.tensor_recovery
#print axioms Bolza.WPHarmonicNorm.tensor_recovery
#print Bolza.WPHarmonicNorm.quadratic_add
#print axioms Bolza.WPHarmonicNorm.quadratic_add
#print Bolza.WPHarmonicNorm.quadratic_real_smul
#print axioms Bolza.WPHarmonicNorm.quadratic_real_smul
#print Bolza.WPHarmonicNorm.tensorLinear
#print axioms Bolza.WPHarmonicNorm.tensorLinear
#print Bolza.WPHarmonicNorm.tensorLinear_injective
#print axioms Bolza.WPHarmonicNorm.tensorLinear_injective
#print Bolza.WPHarmonicNorm.coordinatesReal
#print axioms Bolza.WPHarmonicNorm.coordinatesReal
#print Bolza.WPHarmonicNorm.coordinatesReal_injective
#print axioms Bolza.WPHarmonicNorm.coordinatesReal_injective
#print Bolza.WPHarmonicNorm.finite_real
#print axioms Bolza.WPHarmonicNorm.finite_real
#print Bolza.WPHarmonicNorm.l2_norm_sq
#print axioms Bolza.WPHarmonicNorm.l2_norm_sq
#print Bolza.WPHarmonicNorm.native_memLp
#print axioms Bolza.WPHarmonicNorm.native_memLp
#print Bolza.WPHarmonicNorm.toNativeL2
#print axioms Bolza.WPHarmonicNorm.toNativeL2
#print Bolza.WPHarmonicNorm.native_ae_zero
#print axioms Bolza.WPHarmonicNorm.native_ae_zero
#print Bolza.WPHarmonicNorm.toNativeL2_injective
#print axioms Bolza.WPHarmonicNorm.toNativeL2_injective
#print Bolza.WPHarmonicNorm.nativeNormedGroup
#print axioms Bolza.WPHarmonicNorm.nativeNormedGroup
#print Bolza.WPHarmonicNorm.nativeNormedSpace
#print axioms Bolza.WPHarmonicNorm.nativeNormedSpace
#print Bolza.WPHarmonicNorm.norm_native_wp
#print axioms Bolza.WPHarmonicNorm.norm_native_wp
#print Bolza.WPHarmonicNorm.native_complete
#print axioms Bolza.WPHarmonicNorm.native_complete
#print Bolza.WPHarmonicNorm.native_evaluation_norm
#print axioms Bolza.WPHarmonicNorm.native_evaluation_norm
