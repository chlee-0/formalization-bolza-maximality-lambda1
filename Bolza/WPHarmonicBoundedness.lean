/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPHarmonicNorm
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Bolza.WPHarmonicBoundedness
open Complex Metric Set Topology Filter Bundle MeasureTheory
open scoped ContDiff Manifold ComplexConjugate UpperHalfPlane ENNReal
open GluedCurve CurveAtlas H0RealHolomorphic ThinPartCayleySchwarz
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)

theorem norm_continuousAt_of_openEmbedding {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X → Y) (he : IsOpenEmbedding e)
    (F : Y → ℂ) (g : X → ℂ) (x : X) (hg : ContinuousAt g x)
    (hn : ∀ u,‖F (e u)‖=‖g u‖) : ContinuousAt (fun p => ‖F p‖) (e x) := by
  apply he.continuousAt_iff.mp
  change ContinuousAt (fun u => ‖F (e u)‖) x
  have h : (fun u => ‖F (e u)‖)=(fun u => ‖g u‖) := funext hn
  rw [h]
  exact hg.norm

theorem coefficient_continuousOn {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (ball 0 1)) :
    ContinuousOn (WPDiskMeanValue.coefficient q) (ball 0 1) := by
  have hw : Continuous (fun u : ℂ => (((1-‖u‖^2)^2/4:ℝ):ℂ)) := by fun_prop
  exact (Complex.continuous_conj.comp_continuousOn hq.continuousOn).mul hw.continuousOn

theorem compact_norm_bound {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (F : Y → ℂ) (hc : Continuous (fun p => ‖F p‖)) :
    ∃ k : ℝ,0≤k ∧ ∀ p,‖F p‖≤k := by
  obtain ⟨k,hk⟩ := (isCompact_range hc).bddAbove
  exact ⟨max k 0,le_max_right _ _,fun p => (hk ⟨p,rfl⟩).trans (le_max_left _ _)⟩

section Native
variable (C : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
    (hr : FrameChange.Compatible rho) (hpos : ∀ i k p,0<rho i k p)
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

include sm0 in
theorem real_cover_c1 : ContMDiff Ir Ir 1 pr0 := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  exact (ThinPartRealModel.identity_to_complex.comp sm0.contMDiff).of_le (by simp)

include ep0 ha0 hsys in
theorem native_disk_openEmbedding (z : ℍ) :
    IsOpenEmbedding (fun u : ball (0:ℂ) (Real.tanh ((sys/2)/2)) => pr0 (fromDisk z u)) := by
  have he := WPDiskEmbedding.source_disk_openEmbedding Γ0 e0 z sys (sys/2)
    (fun g hg => WPDiskEmbedding.systole_displacement Γ0 h0 ha0 sys hsys g hg z) (by linarith)
  have hmap : e0 ∘ WPDiskEmbedding.diskProjection Γ0 z (sys/2)=
      (fun u : ball (0:ℂ) (Real.tanh ((sys/2)/2)) => pr0 (fromDisk z u)) := by
    funext u
    exact ep0 _
  rw [hmap] at he
  exact he

include hr hpos hbase ep0 sm0 hg0 ha0 hsys0 hsys in
/-- Continuity is transported from the genuine disk coefficient NORM,no global scalar phase is chosen. -/
theorem native_field_norm_continuousAt_lift (H : RealHolomorphicSection) (z : ℍ) :
    ContinuousAt (fun p => ‖WPDiskNativeEvaluation.field C rho H p‖) (pr0 z) := by
  have hpr := real_cover_c1 pr0 sm0
  have hq := WPDiskRealHolomorphy.disk_holomorphic C rho hr hpos g0 hbase pr0 hpr hg0 H z
  have hc := coefficient_continuousOn hq
  have hR : 0<Real.tanh ((sys/2)/2) := by
    have ht := (WPDiskEmbedding.tanh_lt_tanh_iff 0 ((sys/2)/2)).mpr (by linarith)
    simpa only [Real.tanh_zero] using ht
  let u0 : ball (0:ℂ) (Real.tanh ((sys/2)/2)) := ⟨0,by simpa only [mem_ball,dist_zero_right,norm_zero] using hR⟩
  have h0q : ContinuousAt (WPDiskMeanValue.coefficient (WPDiskRealHarmonicPullback.diskRecovered H.val pr0 z)) (0:ℂ) :=
    hc.continuousAt (isOpen_ball.mem_nhds (by norm_num : (0:ℂ)∈ball (0:ℂ) 1))
  have hsub : ContinuousAt (fun u : ball (0:ℂ) (Real.tanh ((sys/2)/2)) =>
      WPDiskMeanValue.coefficient (WPDiskRealHarmonicPullback.diskRecovered H.val pr0 z) u) u0 :=
    h0q.comp_of_eq (f := (Subtype.val : ball (0:ℂ) (Real.tanh ((sys/2)/2)) → ℂ)) (x := u0)
      continuous_subtypeVal.continuousAt rfl
  have h := norm_continuousAt_of_openEmbedding
    (fun u : ball (0:ℂ) (Real.tanh ((sys/2)/2)) => pr0 (fromDisk z u))
    (native_disk_openEmbedding Γ0 h0 ha0 pr0 e0 ep0 sys hsys z)
    (WPDiskNativeEvaluation.field C rho H)
    (fun u => WPDiskMeanValue.coefficient (WPDiskRealHarmonicPullback.diskRecovered H.val pr0 z) u)
    u0 hsub (fun u => by
      have hu : ‖(u:ℂ)‖<1 := (show ‖(u:ℂ)‖<Real.tanh ((sys/2)/2) from by
        simpa only [mem_ball,dist_zero_right] using u.property).trans (Real.tanh_lt_one _)
      exact (WPDiskRealHarmonicPullback.disk_norm_native C rho hr hpos g0 hbase pr0
        (hpr.mdifferentiable (by simp)) hg0 H z u hu).symm)
  change ContinuousAt (fun p => ‖WPDiskNativeEvaluation.field C rho H p‖) (pr0 (fromDisk z 0)) at h
  rw [fromDisk_zero] at h
  exact h

include hr hpos hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem native_field_norm_continuous (H : RealHolomorphicSection) :
    Continuous (fun p => ‖WPDiskNativeEvaluation.field C rho H p‖) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨z,hz⟩ := Quotient.mk_surjective (e0.symm p)
  have hzp : ThinPartEmbeddedCollar.ambientProjection Γ0 z=e0.symm p := hz
  have hp : pr0 z=p := (ep0 z).symm.trans ((congrArg e0 hzp).trans (e0.apply_symm_apply p))
  rw [← hp]
  exact native_field_norm_continuousAt_lift C rho hr hpos g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys H z

include hr hpos hbase ep0 sm0 hg0 ha0 hsys0 hsys in
/-- The actual compact source gives a bound BEFORE integrability or evaluation is used. -/
theorem native_field_bound (H : RealHolomorphicSection) :
    ∃ k : ℝ,0≤k ∧ ∀ p,‖WPDiskNativeEvaluation.field C rho H p‖≤k :=
  compact_norm_bound _ (native_field_norm_continuous C rho hr hpos g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys H)

include hr hpos hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem family_norm_continuous (mu : WPHarmonicNorm.LocalFamily)
    (hc : BeltramiEnergy.Compatible mu) (hh : WPHarmonicTensorAdmission.Harmonic mu rho) :
    Continuous (fun p => ‖BeltramiEnergy.selected C mu p‖) := by
  have h := native_field_norm_continuous C rho hr hpos g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
    (WPHarmonicTensorAdmission.realTensor mu rho hr hc hh)
  simpa only [WPHarmonicTensorAdmission.selected_recovery mu rho C hr hc hh hpos] using h

include hr hpos hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem family_bound (mu : WPHarmonicNorm.LocalFamily)
    (hc : BeltramiEnergy.Compatible mu) (hh : WPHarmonicTensorAdmission.Harmonic mu rho) :
    ∃ k : ℝ,0≤k ∧ ∀ p,‖BeltramiEnergy.selected C mu p‖≤k :=
  compact_norm_bound _ (family_norm_continuous C rho hr hpos g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys mu hc hh)

include hr hpos hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem regular_bound (s : H0ComplexRegularBundle.RegularTensorSection) :
    ∃ k : ℝ,0≤k ∧ ∀ p,‖BeltramiEnergy.selected C (WPDiskHarmonicPullback.localBeltrami s rho) p‖≤k :=
  family_bound C rho hr hpos g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys _
    (WPDiskHarmonicPullback.localBeltrami_compatible s rho hr hpos)
    (WPHarmonicTensorAdmission.normalized_harmonic rho s hpos)

include hr hpos hbase ep0 sm0 hg0 ha0 hsys0 hsys in
/-- The frozen carrier's AE budget is now DERIVED for every independent compatible harmonic family. -/
theorem bounded_iff_compatible_harmonic (μ : Measure Space) (mu : WPHarmonicNorm.LocalFamily) :
    mu∈WPHarmonicNorm.boundedHarmonics C rho μ ↔
      BeltramiEnergy.Compatible mu ∧ WPHarmonicTensorAdmission.Harmonic mu rho := by
  constructor
  · intro h
    exact ⟨h.1,h.2.1⟩
  · rintro ⟨hc,hh⟩
    obtain ⟨k,hk,hb⟩ := family_bound C rho hr hpos g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys mu hc hh
    exact ⟨hc,hh,k,hk,ae_of_all μ hb⟩

variable (hm : ∀ i k,Measurable (rho i k))
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem automatic_memLp (mu : WPHarmonicNorm.LocalFamily)
    (hc : BeltramiEnergy.Compatible mu) (hh : WPHarmonicTensorAdmission.Harmonic mu rho) :
    MemLp (BeltramiEnergy.selected C mu) 2 μ0 := by
  let f : WPHarmonicNorm.boundedHarmonics C rho μ0 := ⟨mu,
    (bounded_iff_compatible_harmonic C rho hr hpos g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys μ0 mu).mpr ⟨hc,hh⟩⟩
  exact WPHarmonicNorm.native_memLp C rho hr hpos hm g0 Γ0 h0 pr0 e0 ep0 sm0 hg0 f

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem automatic_square_integrable (mu : WPHarmonicNorm.LocalFamily)
    (hc : BeltramiEnergy.Compatible mu) (hh : WPHarmonicTensorAdmission.Harmonic mu rho) :
    Integrable (fun p => ‖BeltramiEnergy.selected C mu p‖^2) μ0 := by
  letI := LocalMaximalityWPNorm.native_finite g0 Γ0 h0 pr0 e0 ep0 sm0 hg0
  obtain ⟨k,hk,hb⟩ := family_bound C rho hr hpos g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys mu hc hh
  exact LocalMaximalityWPNorm.square_integrable μ0
    (WPHarmonicTensorAdmission.selected_measurable mu rho C hr hc hh hpos hm).aestronglyMeasurable hk (ae_of_all μ0 hb)

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem automatic_evaluation (mu : WPHarmonicNorm.LocalFamily)
    (hc : BeltramiEnergy.Compatible mu) (hh : WPHarmonicTensorAdmission.Harmonic mu rho) (p : Space) :
    ‖BeltramiEnergy.selected C mu p‖^2*LocalMaximalityWPNorm.evaluationMass sys≤
      LocalMaximalityWPNorm.wpNormSq μ0 (BeltramiEnergy.selected C mu) := by
  obtain ⟨k,hk,hb⟩ := family_bound C rho hr hpos g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys mu hc hh
  exact WPHarmonicTensorAdmission.native_evaluation (mu := mu) (rho := rho) (C := C) (hr := hr)
    (hc := hc) (hh := hh) (hpos := hpos) (hm := hm) (g0 := g0) (hbase := hbase)
    (Γ0 := Γ0) (h0 := h0) (ha0 := ha0) (pr0 := pr0) (e0 := e0) (ep0 := ep0)
    (sm0 := sm0) (hg0 := hg0) (sys := sys) (hsys0 := hsys0) (hsys := hsys) hk (ae_of_all μ0 hb) p

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem automatic_sup_bound (mu : WPHarmonicNorm.LocalFamily)
    (hc : BeltramiEnergy.Compatible mu) (hh : WPHarmonicTensorAdmission.Harmonic mu rho) :
    (⨆ p,‖BeltramiEnergy.selected C mu p‖)≤LocalMaximalityWPNorm.evaluationConstant sys*
      LocalMaximalityWPNorm.wpNorm μ0 (BeltramiEnergy.selected C mu) := by
  obtain ⟨k,hk,hb⟩ := family_bound C rho hr hpos g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys mu hc hh
  exact WPHarmonicTensorAdmission.native_sup_bound (mu := mu) (rho := rho) (C := C) (hr := hr)
    (hc := hc) (hh := hh) (hpos := hpos) (hm := hm) (g0 := g0) (hbase := hbase)
    (Γ0 := Γ0) (h0 := h0) (ha0 := ha0) (pr0 := pr0) (e0 := e0) (ep0 := ep0)
    (sm0 := sm0) (hg0 := hg0) (sys := sys) (hsys0 := hsys0) (hsys := hsys) hk (ae_of_all μ0 hb)
end Native
end Bolza.WPHarmonicBoundedness

run_cmd do
  for n in [
      ``Bolza.WPHarmonicBoundedness.norm_continuousAt_of_openEmbedding,
      ``Bolza.WPHarmonicBoundedness.coefficient_continuousOn,
      ``Bolza.WPHarmonicBoundedness.compact_norm_bound,
      ``Bolza.WPHarmonicBoundedness.real_cover_c1,
      ``Bolza.WPHarmonicBoundedness.native_disk_openEmbedding,
      ``Bolza.WPHarmonicBoundedness.native_field_norm_continuousAt_lift,
      ``Bolza.WPHarmonicBoundedness.native_field_norm_continuous,
      ``Bolza.WPHarmonicBoundedness.native_field_bound,
      ``Bolza.WPHarmonicBoundedness.family_norm_continuous,
      ``Bolza.WPHarmonicBoundedness.family_bound,
      ``Bolza.WPHarmonicBoundedness.regular_bound,
      ``Bolza.WPHarmonicBoundedness.bounded_iff_compatible_harmonic,
      ``Bolza.WPHarmonicBoundedness.automatic_memLp,
      ``Bolza.WPHarmonicBoundedness.automatic_square_integrable,
      ``Bolza.WPHarmonicBoundedness.automatic_evaluation,
      ``Bolza.WPHarmonicBoundedness.automatic_sup_bound] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in value"

#print Bolza.WPHarmonicBoundedness.norm_continuousAt_of_openEmbedding
#print axioms Bolza.WPHarmonicBoundedness.norm_continuousAt_of_openEmbedding
#print Bolza.WPHarmonicBoundedness.coefficient_continuousOn
#print axioms Bolza.WPHarmonicBoundedness.coefficient_continuousOn
#print Bolza.WPHarmonicBoundedness.compact_norm_bound
#print axioms Bolza.WPHarmonicBoundedness.compact_norm_bound
#print Bolza.WPHarmonicBoundedness.real_cover_c1
#print axioms Bolza.WPHarmonicBoundedness.real_cover_c1
#print Bolza.WPHarmonicBoundedness.native_disk_openEmbedding
#print axioms Bolza.WPHarmonicBoundedness.native_disk_openEmbedding
#print Bolza.WPHarmonicBoundedness.native_field_norm_continuousAt_lift
#print axioms Bolza.WPHarmonicBoundedness.native_field_norm_continuousAt_lift
#print Bolza.WPHarmonicBoundedness.native_field_norm_continuous
#print axioms Bolza.WPHarmonicBoundedness.native_field_norm_continuous
#print Bolza.WPHarmonicBoundedness.native_field_bound
#print axioms Bolza.WPHarmonicBoundedness.native_field_bound
#print Bolza.WPHarmonicBoundedness.family_norm_continuous
#print axioms Bolza.WPHarmonicBoundedness.family_norm_continuous
#print Bolza.WPHarmonicBoundedness.family_bound
#print axioms Bolza.WPHarmonicBoundedness.family_bound
#print Bolza.WPHarmonicBoundedness.regular_bound
#print axioms Bolza.WPHarmonicBoundedness.regular_bound
#print Bolza.WPHarmonicBoundedness.bounded_iff_compatible_harmonic
#print axioms Bolza.WPHarmonicBoundedness.bounded_iff_compatible_harmonic
#print Bolza.WPHarmonicBoundedness.automatic_memLp
#print axioms Bolza.WPHarmonicBoundedness.automatic_memLp
#print Bolza.WPHarmonicBoundedness.automatic_square_integrable
#print axioms Bolza.WPHarmonicBoundedness.automatic_square_integrable
#print Bolza.WPHarmonicBoundedness.automatic_evaluation
#print axioms Bolza.WPHarmonicBoundedness.automatic_evaluation
#print Bolza.WPHarmonicBoundedness.automatic_sup_bound
#print axioms Bolza.WPHarmonicBoundedness.automatic_sup_bound
