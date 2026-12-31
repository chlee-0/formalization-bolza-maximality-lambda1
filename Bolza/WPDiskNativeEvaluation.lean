/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPDiskRealHolomorphy
public import Bolza.LocalMaximalityWPNorm
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Bolza.WPDiskNativeEvaluation
open Complex Metric Set Topology Filter Bundle MeasureTheory
open scoped ContDiff Manifold ComplexConjugate UpperHalfPlane ENNReal
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
theorem integral_le_of_nonneg_lintegral (μ : Measure X) (ν : Measure Y)
    (f : X → ℝ) (g : Y → ℝ) (hf : Integrable f μ) (hg : Integrable g ν)
    (hfn : ∀ x,0≤f x) (hgn : ∀ y,0≤g y)
    (hl : (∫⁻ x,ENNReal.ofReal (f x) ∂μ)≤∫⁻ y,ENNReal.ofReal (g y) ∂ν) :
    (∫ x,f x ∂μ)≤∫ y,g y ∂ν := by
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hgn)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hfn),
    ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ hgn)]
  exact hl

theorem weighted_square (a d : ℝ) :
    ENNReal.ofReal (a^2*d)=ENNReal.ofReal d*ENNReal.ofReal (a^2) := by
  rw [ENNReal.ofReal_mul (sq_nonneg a),mul_comm]


open GluedCurve CurveAtlas H0RealHolomorphic ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
open Bolza.ThinPartCayleySchwarz
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,Plane)

/-- The actual normalized selected field of an ORIGINAL real holomorphic tensor. -/
def field (C : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
    (H : RealHolomorphicSection) : Space → ℂ :=
  BeltramiEnergy.selected C (WPDiskHarmonicPullback.localBeltrami
    (H0RealHolomorphicInverse.fromRealHolomorphic H) rho)

theorem field_measurable (C : MeasurableFrame.Cover)
    (rho : ∀ i k,FrameRegularity.Patch i k → ℝ) (hm : ∀ i k,Measurable (rho i k))
    (H : RealHolomorphicSection) : Measurable (field C rho H) :=
  WPDiskHarmonicPullback.selected_measurable _ C rho hm

section Native
variable (C : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
    (hr : FrameChange.Compatible rho) (hpos : ∀ i k p,0<rho i k p)
    (hm : ∀ i k,Measurable (rho i k))
    (g0 : RiemannianBundle (fun p : Space => TangentSpace Ir p))
    (hbase : ∀ p v w,g0.g.inner p v w=FrameChange.assembledMetric C rho p v w)
    (Γ0 : Subgroup (ℍ ≃ᵢ ℍ)) (h0 : LocalDisjoint Γ0) (ha0 : AnalyticAction Γ0)
    (pr0 : ℍ → Space) (e0 : Ambient Γ0 ≃ₜ Space)
    (ep0 : ∀ z,e0 (ambientProjection Γ0 z)=pr0 z)
    (sm0 : letI := LocalMaximalityCurveModelVolume.baseMetric
      letI := ThinPartRealModel.chartedSpace Space
      IsLocalDiffeomorph Ir P ω pr0)
    (hg0 : ∀ (z : ℍ) (v w : TangentSpace Ir z),g0.g.inner (pr0 z)
      (mfderiv Ir Ir pr0 z v) (mfderiv Ir Ir pr0 z w)=
      upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z w))
    (H : RealHolomorphicSection) (sys : ℝ) (hsys0 : 0<sys)
    (hsys : ENNReal.ofReal sys≤ThinPartClosedLoops.c1Systole Γ0 h0 ha0)
local notation "μ0" => LocalMaximalityCurveDensityTransport.sourceVolume g0 Γ0 h0 e0
local notation "νH" => field C rho H
variable {k : ℝ} (hk : 0≤k)
    (hb : ∀ᵐ p ∂LocalMaximalityCurveDensityTransport.sourceVolume g0 Γ0 h0 e0,
      ‖field C rho H p‖≤k)

include hm ep0 sm0 hg0 hk hb in
/-- Global square-norm integrability follows from finite native area and the admitted field bound. -/
theorem native_square_integrable : Integrable (fun p => ‖νH p‖^2) μ0 := by
  letI := LocalMaximalityWPNorm.native_finite g0 Γ0 h0 pr0 e0 ep0 sm0 hg0
  exact LocalMaximalityWPNorm.square_integrable μ0 (field_measurable C rho hm H).aestronglyMeasurable hk hb

include ep0 sm0 hg0 ha0 hsys in
/-- Derive the SAME-reference extended comparison from the actual C1 systole and native disk area. -/
theorem native_lintegral_le (z : ℍ) (ν : Space → ℂ) (hν : Measurable ν) :
    (∫⁻ u in ball (0:ℂ) (Real.tanh (sys/4)),
      ENNReal.ofReal (WPDiskMeanValue.density u)*ENNReal.ofReal (‖ν (pr0 (fromDisk z u))‖^2))≤
      ∫⁻ p,ENNReal.ofReal (‖ν p‖^2) ∂μ0 := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := g0)
  have he : (sys/2)/2=sys/4 := by ring
  rw [← he]
  exact WPDiskVolume.native_disk_lintegral_le Γ0 h0 pr0 e0 ep0 sm0 z sys (sys/2)
    (fun g hg => WPDiskEmbedding.systole_displacement Γ0 h0 ha0 sys hsys g hg z) (by linarith)
    (LocalMaximalityCurveDensityRegularity.cover_isometry g0 pr0 sm0 hg0)
    (fun p => ENNReal.ofReal (‖ν p‖^2)) (ENNReal.measurable_ofReal.comp (hν.norm.pow_const 2))

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hk hb in
/-- Real WP disk mass is bounded by the full native integral, after proving both integrability obligations. -/
theorem native_disk_integral_le (z : ℍ) :
    WPDiskMeanValue.diskWPSq (WPDiskRealHarmonicPullback.diskRecovered H.val pr0 z)
      (Real.tanh (sys/4)) ≤ LocalMaximalityWPNorm.wpNormSq μ0 νH := by
  have hpr : ContMDiff Ir Ir 1 pr0 := by
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    exact (ThinPartRealModel.identity_to_complex.comp sm0.contMDiff).of_le (by simp)
  have hq := WPDiskRealHolomorphy.disk_holomorphic C rho hr hpos g0 hbase pr0 hpr hg0 H z
  have hdi := WPDiskMeanValue.disk_integrable hq (Real.tanh_lt_one (sys/4))
  have hsi := native_square_integrable (C := C) (rho := rho) (hm := hm) (g0 := g0)
    (Γ0 := Γ0) (h0 := h0) (pr0 := pr0) (e0 := e0) (ep0 := ep0) (sm0 := sm0) (hg0 := hg0)
    (H := H) hk hb
  apply integral_le_of_nonneg_lintegral _ _ _ _ hdi hsi
    (fun u => mul_nonneg (sq_nonneg _) (by
      unfold WPDiskMeanValue.density
      exact div_nonneg (by norm_num) (sq_nonneg _))) (fun p => sq_nonneg _)
  have hl := native_lintegral_le (g0 := g0) (Γ0 := Γ0) (h0 := h0) (ha0 := ha0)
    (pr0 := pr0) (e0 := e0) (ep0 := ep0) (sm0 := sm0) (hg0 := hg0) (sys := sys) hsys z νH
    (field_measurable C rho hm H)
  refine le_trans ?_ hl
  apply le_of_eq
  apply setLIntegral_congr_fun measurableSet_ball
  intro u hu
  dsimp only
  have hu1 : ‖u‖<1 := (show ‖u‖<Real.tanh (sys/4) from by
    simpa only [mem_ball,dist_zero_right] using hu).trans (Real.tanh_lt_one _)
  have hn := WPDiskRealHarmonicPullback.disk_norm_native C rho hr hpos g0 hbase pr0
    (hpr.mdifferentiable (by simp)) hg0 H z u hu1
  rw [hn]
  exact weighted_square _ _

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hk hb in
/-- The center identity transfers actual mean-value evaluation to every lifted native point. -/
theorem native_evaluation_at_lift (z : ℍ) :
    ‖νH (pr0 z)‖^2*LocalMaximalityWPNorm.evaluationMass sys≤
      LocalMaximalityWPNorm.wpNormSq μ0 νH := by
  have hpr : ContMDiff Ir Ir 1 pr0 := by
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    exact (ThinPartRealModel.identity_to_complex.comp sm0.contMDiff).of_le (by simp)
  have hq := WPDiskRealHolomorphy.disk_holomorphic C rho hr hpos g0 hbase pr0 hpr hg0 H z
  have hR : 0≤Real.tanh (sys/4) := by
    have ht := (WPDiskEmbedding.tanh_lt_tanh_iff 0 (sys/4)).mpr (by linarith)
    simpa only [Real.tanh_zero] using ht.le
  have he := WPDiskMeanValue.disk_evaluation hq hR (Real.tanh_lt_one (sys/4))
  have hn := WPDiskRealHarmonicPullback.disk_norm_native C rho hr hpos g0 hbase pr0
    (hpr.mdifferentiable (by simp)) hg0 H z 0 (by norm_num)
  rw [fromDisk_zero] at hn
  change ‖WPDiskMeanValue.coefficient _ 0‖=‖νH (pr0 z)‖ at hn
  have hfirst : ‖νH (pr0 z)‖^2*LocalMaximalityWPNorm.evaluationMass sys≤
      WPDiskMeanValue.diskWPSq (WPDiskRealHarmonicPullback.diskRecovered H.val pr0 z) (Real.tanh (sys/4)) := by
    rw [← hn,mul_comm]
    exact he
  exact hfirst.trans (native_disk_integral_le (C := C) (rho := rho) (hr := hr) (hpos := hpos) (hm := hm) (g0 := g0)
    (hbase := hbase) (Γ0 := Γ0) (h0 := h0) (ha0 := ha0) (pr0 := pr0) (e0 := e0)
    (ep0 := ep0) (sm0 := sm0) (hg0 := hg0) (H := H) (sys := sys) (hsys0 := hsys0)
    (hsys := hsys) (hk := hk) (hb := hb) z)

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hk hb in
/-- Every original surface point has an actual lift through e0 and the quotient projection. -/
theorem native_evaluation (p : Space) :
    ‖νH p‖^2*LocalMaximalityWPNorm.evaluationMass sys≤
      LocalMaximalityWPNorm.wpNormSq μ0 νH := by
  obtain ⟨z,hz⟩ := Quotient.mk_surjective (e0.symm p)
  have hzp : ambientProjection Γ0 z=e0.symm p := hz
  have hp : pr0 z=p := (ep0 z).symm.trans ((congrArg e0 hzp).trans (e0.apply_symm_apply p))
  simpa only [hp] using native_evaluation_at_lift (C := C) (rho := rho) (hr := hr) (hpos := hpos) (hm := hm) (g0 := g0)
    (hbase := hbase) (Γ0 := Γ0) (h0 := h0) (ha0 := ha0) (pr0 := pr0) (e0 := e0)
    (ep0 := ep0) (sm0 := sm0) (hg0 := hg0) (H := H) (sys := sys) (hsys0 := hsys0)
    (hsys := hsys) (hk := hk) (hb := hb) z

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hk hb in
/-- Symbolic S bound for this actual native tensor-derived field; no decimal bound is supplied. -/
theorem native_norm_bound (p : Space) :
    ‖νH p‖≤LocalMaximalityWPNorm.evaluationConstant sys*LocalMaximalityWPNorm.wpNorm μ0 νH := by
  have hc := LocalMaximalityWPNorm.evaluationMass_pos hsys0
  have he := native_evaluation (C := C) (rho := rho) (hr := hr) (hpos := hpos) (hm := hm) (g0 := g0)
    (hbase := hbase) (Γ0 := Γ0) (h0 := h0) (ha0 := ha0) (pr0 := pr0) (e0 := e0)
    (ep0 := ep0) (sm0 := sm0) (hg0 := hg0) (H := H) (sys := sys) (hsys0 := hsys0)
    (hsys := hsys) (hk := hk) (hb := hb) p
  have hh := (le_div_iff₀ hc).mpr he
  have hs := Real.sqrt_le_sqrt hh
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_div (LocalMaximalityWPNorm.wpNormSq_nonneg μ0 νH)] at hs
  rw [LocalMaximalityWPNorm.evaluationConstant_eq,Real.sqrt_div (by norm_num : (0:ℝ)≤1),Real.sqrt_one]
  simpa only [LocalMaximalityWPNorm.wpNorm,one_div,mul_comm,div_eq_mul_inv,one_mul] using hs

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hk hb in
theorem native_sup_bound :
    (⨆ p,‖νH p‖)≤LocalMaximalityWPNorm.evaluationConstant sys*LocalMaximalityWPNorm.wpNorm μ0 νH := by
  letI : Nonempty Space := ⟨pr0 UpperHalfPlane.I⟩
  exact ciSup_le (native_norm_bound (C := C) (rho := rho) (hr := hr) (hpos := hpos) (hm := hm) (g0 := g0)
    (hbase := hbase) (Γ0 := Γ0) (h0 := h0) (ha0 := ha0) (pr0 := pr0) (e0 := e0)
    (ep0 := ep0) (sm0 := sm0) (hg0 := hg0) (H := H) (sys := sys) (hsys0 := hsys0)
    (hsys := hsys) (hk := hk) (hb := hb))
end Native
end Bolza.WPDiskNativeEvaluation

run_cmd do
  for n in [
      ``Bolza.WPDiskNativeEvaluation.integral_le_of_nonneg_lintegral,
      ``Bolza.WPDiskNativeEvaluation.weighted_square,
      ``Bolza.WPDiskNativeEvaluation.field,
      ``Bolza.WPDiskNativeEvaluation.field_measurable,
      ``Bolza.WPDiskNativeEvaluation.native_square_integrable,
      ``Bolza.WPDiskNativeEvaluation.native_lintegral_le,
      ``Bolza.WPDiskNativeEvaluation.native_disk_integral_le,
      ``Bolza.WPDiskNativeEvaluation.native_evaluation_at_lift,
      ``Bolza.WPDiskNativeEvaluation.native_evaluation,
      ``Bolza.WPDiskNativeEvaluation.native_norm_bound,
      ``Bolza.WPDiskNativeEvaluation.native_sup_bound] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in value"

#print Bolza.WPDiskNativeEvaluation.integral_le_of_nonneg_lintegral
#print axioms Bolza.WPDiskNativeEvaluation.integral_le_of_nonneg_lintegral
#print Bolza.WPDiskNativeEvaluation.weighted_square
#print axioms Bolza.WPDiskNativeEvaluation.weighted_square
#print Bolza.WPDiskNativeEvaluation.field
#print axioms Bolza.WPDiskNativeEvaluation.field
#print Bolza.WPDiskNativeEvaluation.field_measurable
#print axioms Bolza.WPDiskNativeEvaluation.field_measurable
#print Bolza.WPDiskNativeEvaluation.native_square_integrable
#print axioms Bolza.WPDiskNativeEvaluation.native_square_integrable
#print Bolza.WPDiskNativeEvaluation.native_lintegral_le
#print axioms Bolza.WPDiskNativeEvaluation.native_lintegral_le
#print Bolza.WPDiskNativeEvaluation.native_disk_integral_le
#print axioms Bolza.WPDiskNativeEvaluation.native_disk_integral_le
#print Bolza.WPDiskNativeEvaluation.native_evaluation_at_lift
#print axioms Bolza.WPDiskNativeEvaluation.native_evaluation_at_lift
#print Bolza.WPDiskNativeEvaluation.native_evaluation
#print axioms Bolza.WPDiskNativeEvaluation.native_evaluation
#print Bolza.WPDiskNativeEvaluation.native_norm_bound
#print axioms Bolza.WPDiskNativeEvaluation.native_norm_bound
#print Bolza.WPDiskNativeEvaluation.native_sup_bound
#print axioms Bolza.WPDiskNativeEvaluation.native_sup_bound
