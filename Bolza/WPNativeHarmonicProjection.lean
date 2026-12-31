/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeBeltramiComplex
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Bolza.WPNativeHarmonicProjection
open Complex Metric Set Topology Filter Bundle MeasureTheory
open scoped ContDiff Manifold ComplexConjugate UpperHalfPlane ENNReal
open GluedCurve CurveAtlas LocalConformalFrame
attribute [local instance] WPNativeBeltramiComplex.fieldAddCommGroup
attribute [local instance] WPNativeBeltramiComplex.complexModule
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
section Generic
variable {K E : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace K]
    (e : K →ₗᵢ[ℂ] E)
theorem range_complete : CompleteSpace e.toLinearMap.range :=
  e.equivRange.symm.toIsometryEquiv.completeSpace

theorem range_closed : IsClosed (Set.range e) :=
  e.isometry.isClosedEmbedding.isClosed_range

/-- Projection to an independently given complete carrier, through its actual isometric range. -/
def project : E →L[ℂ] K := by
  letI := range_complete e
  exact e.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    e.toLinearMap.range.orthogonalProjectionOnto

theorem project_image (x : K) : project e (e x)=x := by
  letI := range_complete e
  change e.equivRange.symm (e.toLinearMap.range.orthogonalProjectionOnto (e x))=x
  have h : e.toLinearMap.range.orthogonalProjectionOnto (e x)=e.equivRange x := by
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (e.equivRange x)
  rw [h]
  exact e.equivRange.symm_apply_apply x

theorem project_norm (x : E) : ‖project e x‖≤‖x‖ := by
  letI := range_complete e
  change ‖e.equivRange.symm (e.toLinearMap.range.orthogonalProjectionOnto x)‖≤‖x‖
  rw [e.equivRange.symm.norm_map]
  exact Submodule.norm_orthogonalProjectionOnto_apply_le _ x

theorem image_project (x : E) : letI := range_complete e;
    e (project e x)=e.toLinearMap.range.starProjection x := by
  letI := range_complete e
  exact congrArg (fun y : e.toLinearMap.range => (y : E))
    (e.equivRange.apply_symm_apply (e.toLinearMap.range.orthogonalProjectionOnto x))

theorem residual_orthogonal (x : E) : x-e (project e x)∈e.toLinearMap.rangeᗮ := by
  letI := range_complete e
  rw [image_project]
  exact Submodule.sub_starProjection_mem_orthogonal (K := e.toLinearMap.range) x

end Generic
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
local notation "H" => WPHarmonicNorm.boundedHarmonics C rho μ0

local notation "A" => Lp ℂ 2 μ0
local notation "N" => WPNativeBeltramiComplex.nativeNormedGroup C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
local notation "V" => WPNativeBeltramiComplex.nativeNormedSpace C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
local notation "L" => WPNativeBeltramiComplex.toBounded C rho hr hpos g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
local notation "T" => WPHarmonicNorm.toNativeL2 C rho hr hpos hm g0 Γ0 h0 pr0 e0 ep0 sm0 hg0

/-- Actual selected normalized field in native L2;the finite AE budget is derived upstream. -/
def toNativeL2 : K →ₗ[ℂ] A := (T).comp L
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem toNativeL2_ae (F : K) :
    (fun p => (toNativeL2 C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F) p)=ᵐ[μ0]
      BeltramiEnergy.selected C (WPNativeBeltramiField.coefficients F.val) := by
  exact (WPHarmonicNorm.native_memLp C rho hr hpos hm g0 Γ0 h0 pr0 e0 ep0 sm0 hg0 (L F)).coeFn_toLp

/-- Both installed norms are induced from this very same native L2 map. -/
def embedding : letI := N;letI := V;K →ₗᵢ[ℂ] A := by
  letI := N
  letI := V
  exact { toLinearMap := toNativeL2 C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys, norm_map' := fun _ => rfl }
local notation "E2" => embedding C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem embedding_apply (F : K) : letI := N;letI := V;
    E2 F=toNativeL2 C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F := by
  rfl
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem native_range_complete : letI := N;letI := V;
    CompleteSpace (E2).toLinearMap.range := by
  letI := N
  letI : UniformSpace K := (N).toUniformSpace
  letI := V
  letI : @CompleteSpace K (N).toUniformSpace := WPNativeBeltramiComplex.native_complete C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
  exact range_complete E2
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem native_range_closed : letI := N;letI := V;
    IsClosed (Set.range E2) := by
  letI := N
  letI : UniformSpace K := (N).toUniformSpace
  letI := V
  letI : @CompleteSpace K (N).toUniformSpace := WPNativeBeltramiComplex.native_complete C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
  exact range_closed E2

/-- Native fixed-cover harmonic projection to the independent intrinsic field carrier. -/
def projection : letI := N;letI := V;A →L[ℂ] K := by
  letI := N
  letI : UniformSpace K := (N).toUniformSpace
  letI := V
  letI : @CompleteSpace K (N).toUniformSpace := WPNativeBeltramiComplex.native_complete C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
  exact project E2
local notation "P2" => projection C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem projection_image (F : K) : letI := N;letI := V;
    P2 (E2 F)=F := by
  letI := N
  letI : UniformSpace K := (N).toUniformSpace
  letI := V
  letI : @CompleteSpace K (N).toUniformSpace := WPNativeBeltramiComplex.native_complete C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
  exact project_image E2 F
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem projection_norm (x : A) : letI := N;letI := V;
    ‖P2 x‖≤‖x‖ := by
  letI := N
  letI : UniformSpace K := (N).toUniformSpace
  letI := V
  letI : @CompleteSpace K (N).toUniformSpace := WPNativeBeltramiComplex.native_complete C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
  exact project_norm E2 x
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem projection_metric (x : A) : letI := N;letI := V;
    Real.sqrt (WPNativeBeltramiField.wpNormSq (P2 x).val g0 μ0)≤‖x‖ := by
  letI := N
  letI := V
  rw [← WPNativeBeltramiComplex.norm_native_wp C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys (P2 x)]
  exact projection_norm C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys x
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem projection_residual (x : A) : letI := N;letI := V;
    x-E2 (P2 x)∈(E2).toLinearMap.rangeᗮ := by
  letI := N
  letI : UniformSpace K := (N).toUniformSpace
  letI := V
  letI : @CompleteSpace K (N).toUniformSpace := WPNativeBeltramiComplex.native_complete C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
  exact residual_orthogonal E2 x
end Native
end Bolza.WPNativeHarmonicProjection

run_cmd do
  for n in [
      ``Bolza.WPNativeHarmonicProjection.range_complete,
      ``Bolza.WPNativeHarmonicProjection.range_closed,
      ``Bolza.WPNativeHarmonicProjection.project,
      ``Bolza.WPNativeHarmonicProjection.project_image,
      ``Bolza.WPNativeHarmonicProjection.project_norm,
      ``Bolza.WPNativeHarmonicProjection.image_project,
      ``Bolza.WPNativeHarmonicProjection.residual_orthogonal,
      ``Bolza.WPNativeHarmonicProjection.toNativeL2,
      ``Bolza.WPNativeHarmonicProjection.toNativeL2_ae,
      ``Bolza.WPNativeHarmonicProjection.embedding,
      ``Bolza.WPNativeHarmonicProjection.embedding_apply,
      ``Bolza.WPNativeHarmonicProjection.native_range_complete,
      ``Bolza.WPNativeHarmonicProjection.native_range_closed,
      ``Bolza.WPNativeHarmonicProjection.projection,
      ``Bolza.WPNativeHarmonicProjection.projection_image,
      ``Bolza.WPNativeHarmonicProjection.projection_norm,
      ``Bolza.WPNativeHarmonicProjection.projection_metric,
      ``Bolza.WPNativeHarmonicProjection.projection_residual] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in value"

#print Bolza.WPNativeHarmonicProjection.range_complete
#print axioms Bolza.WPNativeHarmonicProjection.range_complete
#print Bolza.WPNativeHarmonicProjection.range_closed
#print axioms Bolza.WPNativeHarmonicProjection.range_closed
#print Bolza.WPNativeHarmonicProjection.project
#print axioms Bolza.WPNativeHarmonicProjection.project
#print Bolza.WPNativeHarmonicProjection.project_image
#print axioms Bolza.WPNativeHarmonicProjection.project_image
#print Bolza.WPNativeHarmonicProjection.project_norm
#print axioms Bolza.WPNativeHarmonicProjection.project_norm
#print Bolza.WPNativeHarmonicProjection.image_project
#print axioms Bolza.WPNativeHarmonicProjection.image_project
#print Bolza.WPNativeHarmonicProjection.residual_orthogonal
#print axioms Bolza.WPNativeHarmonicProjection.residual_orthogonal
#print Bolza.WPNativeHarmonicProjection.toNativeL2
#print axioms Bolza.WPNativeHarmonicProjection.toNativeL2
#print Bolza.WPNativeHarmonicProjection.toNativeL2_ae
#print axioms Bolza.WPNativeHarmonicProjection.toNativeL2_ae
#print Bolza.WPNativeHarmonicProjection.embedding
#print axioms Bolza.WPNativeHarmonicProjection.embedding
#print Bolza.WPNativeHarmonicProjection.embedding_apply
#print axioms Bolza.WPNativeHarmonicProjection.embedding_apply
#print Bolza.WPNativeHarmonicProjection.native_range_complete
#print axioms Bolza.WPNativeHarmonicProjection.native_range_complete
#print Bolza.WPNativeHarmonicProjection.native_range_closed
#print axioms Bolza.WPNativeHarmonicProjection.native_range_closed
#print Bolza.WPNativeHarmonicProjection.projection
#print axioms Bolza.WPNativeHarmonicProjection.projection
#print Bolza.WPNativeHarmonicProjection.projection_image
#print axioms Bolza.WPNativeHarmonicProjection.projection_image
#print Bolza.WPNativeHarmonicProjection.projection_norm
#print axioms Bolza.WPNativeHarmonicProjection.projection_norm
#print Bolza.WPNativeHarmonicProjection.projection_metric
#print axioms Bolza.WPNativeHarmonicProjection.projection_metric
#print Bolza.WPNativeHarmonicProjection.projection_residual
#print axioms Bolza.WPNativeHarmonicProjection.projection_residual
