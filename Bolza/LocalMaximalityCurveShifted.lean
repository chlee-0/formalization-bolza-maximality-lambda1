/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityCurveFullEnergy
public import Bolza.LocalMaximalitySourceShifted
public import Bolza.LocalMaximalityShiftedGraph
public import Bolza.LocalMaximalityCurveForms
public import Bolza.KernelLoads
public import Bolza.LocalMaximalityCurveCoercive
public import Bolza.LocalMaximalityCurveCoefficientEnergy
public import Bolza.HigherEnergy
public import Bolza.LocalMaximalityHigherGraphBounds
public import Bolza.LocalMaximalitySourceCoerciveTransport
public import Bolza.ReferenceResolvent
public import Bolza.LocalMaximalitySourceMeanZero
public import Bolza.LocalMaximalityCurveGraph
public import Bolza.LocalMaximalityCurveDensityTransport
public import Bolza.LocalMaximalityCurveMetricAction
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurveShifted
attribute [local irreducible] LocalMaximalityCurveMetric.bundle
open Topology Set MeasureTheory Bundle
open scoped Manifold ContDiff UpperHalfPlane ENNReal InnerProductSpace
open GluedCurve CurveAtlas ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
open LocalMaximalityCurveDensityTransport
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)

variable [g0 : RiemannianBundle (fun p : Space => TangentSpace C p)]
  [IsContinuousRiemannianBundle ℂ (fun p : Space => TangentSpace C p)]
  (mu : ∀ i k,FrameRegularity.Patch i k → ℂ) (hc : BeltramiEnergy.Compatible mu)
  (cover : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
  (hr : FrameChange.Compatible rho)
  (hbase : ∀ p (v w : TangentSpace C p),g0.g.inner p v w=FrameChange.assembledMetric cover rho p v w)
  (phi : Space → ℝ) (hsmall : ∀ p,‖BeltramiEnergy.selected cover mu p‖<1)
local notation "gH" => LocalMaximalityCurveMetric.bundle (g0 := g0) mu hc cover phi hsmall
variable
  (pr0 prh : ℍ → Space)
  (sm0 : letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    IsLocalDiffeomorph C P ω pr0)
  (smh : letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    IsLocalDiffeomorph C P ω prh)
  (hg0 : ∀ (z : ℍ) (v w : TangentSpace C z),g0.g.inner (pr0 z)
    (mfderiv C C pr0 z v) (mfderiv C C pr0 z w)=
      upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z w))
  (hgh : ∀ (z : ℍ) (v w : TangentSpace C z),
    (LocalMaximalityCurveMetric.bundle (g0 := g0) mu hc cover phi hsmall).g.inner (prh z)
    (mfderiv C C prh z v) (mfderiv C C prh z w)=
      upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z w))
local notation "r" => LocalMaximalityCurveVolume.areaRatio mu cover phi
local notation "ν0" => LocalMaximalityCurveModelVolume.realAtlasVolume g0
local notation "νH" => LocalMaximalityCurveModelVolume.realAtlasVolume gH
variable (Γ0 Γh : Subgroup (ℍ ≃ᵢ ℍ)) (h0 : LocalDisjoint Γ0) (hh : LocalDisjoint Γh)
  (e0 : Ambient Γ0 ≃ₜ Space) (eh : Ambient Γh ≃ₜ Space)
  (ep0 : ∀ z,e0 (ambientProjection Γ0 z)=pr0 z)
  (eph : ∀ z,eh (ambientProjection Γh z)=prh z)
local notation "μ0" => sourceVolume g0 Γ0 h0 e0
local notation "μH" => sourceVolume gH Γh hh eh
include hc hr hbase hsmall sm0 smh hg0 hgh ep0 eph


/-- Actual shifted forms and all full-H1 L2-load weak equations, with constants retained. -/
theorem shifted_transport (A0 : ThinPartAmbientL2.Cover Γ0 h0) (Ah : ThinPartAmbientL2.Cover Γh hh)
    (k : ℝ) (hk : 0≤k) (hk1 : k<1)
    (cs : ℝ) (hcs : 0<cs)
    (hmu : AEStronglyMeasurable (BeltramiEnergy.selected cover mu) μ0)
    (hm : ∀ᵐ p ∂μ0,‖BeltramiEnergy.selected cover mu p‖≤k) :
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  let G0 := LocalMaximalityModelMetric.bundle (gC := g0)
  let GH := LocalMaximalityModelMetric.bundle (gC := gH)
  let hG0 := LocalMaximalityCurveDensityRegularity.cover_isometry g0 pr0 sm0 hg0
  let hGH := LocalMaximalityCurveDensityRegularity.cover_isometry gH prh smh hgh
  let sp0 := sourceCover_surjective Γ0 pr0 e0 ep0
  let sph := sourceCover_surjective Γh prh eh eph
  letI := G0
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr0 sm0 hG0 sp0
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : Space => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let H0 := ThinPartSourceH1.ScalarH1 Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  letI : NormedAddCommGroup H0 := ThinPartSourceH1.scalarNormedGroup Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  letI : NormedSpace ℝ H0 := ThinPartSourceH1.scalarNormedSpace Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  letI : InnerProductSpace ℝ H0 := ThinPartSourceH1.scalarInnerProduct Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  letI : CompleteSpace H0 := ThinPartSourceH1.scalar_complete Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let F0 := LocalMaximalitySourceShifted.reference Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let D0 := LocalMaximalitySourceRayleigh.energyForm Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let M0 := LocalMaximalitySourceRayleigh.massForm Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let lf := LocalMaximalitySourceShifted.load Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let V := fun (u : H0) p => ThinPartSourceH1.gradient Γ0 h0 pr0 e0 ep0 sm0 hG0 A0 u p
  letI := GH
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle prh smh hGH sph
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : Space => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let Hh := ThinPartSourceH1.ScalarH1 Γh hh prh eh eph smh hGH Ah
  letI : NormedAddCommGroup Hh := ThinPartSourceH1.scalarNormedGroup Γh hh prh eh eph smh hGH Ah
  letI : NormedSpace ℝ Hh := ThinPartSourceH1.scalarNormedSpace Γh hh prh eh eph smh hGH Ah
  let Dh := LocalMaximalitySourceRayleigh.energyForm Γh hh prh eh eph smh hGH Ah
  let K := fun (u v : H0) p => FrameChange.assembledMetric cover rho p
    (InverseMetric.actual mu cover p (LocalMaximalityModelMetric.tangentEquiv p (V u p)))
    (LocalMaximalityModelMetric.tangentEquiv p (V v p))
  MemLp (fun p => ‖BeltramiEnergy.selected cover mu p‖^2) 2 μ0 ∧
  ∃ D : H0 →ₗ[ℝ] (Space → ℂ), ∃ hD : ∀ u,MemLp (D u) 2 μ0,
    (∀ u,D u =ᵐ[μ0] LocalMaximalityCurveH1Coefficient.raw cover rho (V u)) ∧
    (∀ u,GradientForm.energy μ0 (D u)=D0 u u) ∧
    (∀ u v,NonlinearForm.integralForm μ0 D hD u v=D0 u v) ∧
    ∃ values : H0 →ₗ[ℝ] (Space → ℝ), ∃ hv : ∀ u,MemLp (values u) 2 μ0,
      (∀ u,values u =ᵐ[μ0] u.val) ∧
      ∃ (F : H0 ≃L[ℝ] Hh) (Q : CoerciveForm H0),
        (∀ u,(F u).val =ᵐ[μH] u.val ∧ (F u).val =ᵐ[μ0] u.val) ∧
        (∀ u v,Integrable (K u v) μ0 ∧
          Dh (F u) (F v)=∫ p,K u v p ∂μ0) ∧
        (∀ u v,Integrable (fun p => (cs*KernelForm.weight (BeltramiEnergy.selected cover mu) p)*u.val p*v.val p) μ0 ∧
          Q.form u v=Dh (F u) (F v)+
            ∫ p,(cs*KernelForm.weight (BeltramiEnergy.selected cover mu) p)*u.val p*v.val p ∂μ0) ∧
        (Q.c=min ((1-k)/(1+k)) (cs*(1-k^2))) ∧
        (∀ u,KernelForm.coercivity k cs*F0.form u u≤Q.form u u) ∧
        (∀ u v,Q.form u v=Q.form v u) ∧
        (∀ (f : Lp ℝ 2 μ0) v,
          let u := Q.solve (lf f)
          Dh (F u) (F v)+∫ p,(cs*KernelForm.weight (BeltramiEnergy.selected cover mu) p)*u.val p*v.val p ∂μ0
            =∫ p,f p*v.val p ∂μ0) ∧
        (∀ (ell : H0 →L[ℝ] ℝ) (L : ℝ),0≤L →
          (∀ v,|ell v|≤L*Real.sqrt (F0.form v v)) →
          Real.sqrt (F0.form (Q.solve ell) (Q.solve ell))≤L/KernelForm.coercivity k cs) ∧
        (∀ (ell : H0 →L[ℝ] ℝ) (trial : H0) (L : ℝ),0≤L →
          (∀ v,|(ell-Q.form trial) v|≤L*Real.sqrt (F0.form v v)) →
          Real.sqrt (F0.form (Q.solve ell-trial) (Q.solve ell-trial))≤L/KernelForm.coercivity k cs) ∧
        (∀ chi psi,inner ℝ (F0.operator chi) (Q.inverse (F0.operator psi))=
          F0.form chi psi-(Q.form-F0.form) psi chi+
          inner ℝ ((Q.operator-F0.operator) chi) (Q.inverse ((Q.operator-F0.operator) psi)))
 := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  let G0 := LocalMaximalityModelMetric.bundle (gC := g0)
  let GH := LocalMaximalityModelMetric.bundle (gC := gH)
  let hG0 := LocalMaximalityCurveDensityRegularity.cover_isometry g0 pr0 sm0 hg0
  let hGH := LocalMaximalityCurveDensityRegularity.cover_isometry gH prh smh hgh
  let sp0 := sourceCover_surjective Γ0 pr0 e0 ep0
  let sph := sourceCover_surjective Γh prh eh eph
  letI := G0
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr0 sm0 hG0 sp0
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : Space => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let H0 := ThinPartSourceH1.ScalarH1 Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  letI : NormedAddCommGroup H0 := ThinPartSourceH1.scalarNormedGroup Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  letI : NormedSpace ℝ H0 := ThinPartSourceH1.scalarNormedSpace Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  letI : InnerProductSpace ℝ H0 := ThinPartSourceH1.scalarInnerProduct Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  letI : CompleteSpace H0 := ThinPartSourceH1.scalar_complete Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let F0 := LocalMaximalitySourceShifted.reference Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let D0 := LocalMaximalitySourceRayleigh.energyForm Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let M0 := LocalMaximalitySourceRayleigh.massForm Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let lf := LocalMaximalitySourceShifted.load Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let V := fun (u : H0) p => ThinPartSourceH1.gradient Γ0 h0 pr0 e0 ep0 sm0 hG0 A0 u p
  letI := GH
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle prh smh hGH sph
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : Space => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let Hh := ThinPartSourceH1.ScalarH1 Γh hh prh eh eph smh hGH Ah
  letI : NormedAddCommGroup Hh := ThinPartSourceH1.scalarNormedGroup Γh hh prh eh eph smh hGH Ah
  letI : NormedSpace ℝ Hh := ThinPartSourceH1.scalarNormedSpace Γh hh prh eh eph smh hGH Ah
  let Dh := LocalMaximalitySourceRayleigh.energyForm Γh hh prh eh eph smh hGH Ah
  let K := fun (u v : H0) p => FrameChange.assembledMetric cover rho p
    (InverseMetric.actual mu cover p (LocalMaximalityModelMetric.tangentEquiv p (V u p)))
    (LocalMaximalityModelMetric.tangentEquiv p (V v p))
  obtain ⟨D,hD,hAE,he,hbaseD,hbound,hformbound⟩ :=
    LocalMaximalityCurveFullEnergy.energy_admission cover rho hr hbase pr0 sm0 hg0 Γ0 h0 e0 ep0 A0
  have hvalues : ∃ values : H0 →ₗ[ℝ] (Space → ℝ),
      (∀ u,MemLp (values u) 2 μ0) ∧ (∀ u,values u =ᵐ[μ0] u.val) := by
    letI := G0
    exact LocalMaximalitySourceShifted.value_section Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  obtain ⟨values,hv,hvalues⟩ := hvalues
  have hmass (u v : H0) : MassWeak.mass μ0 values hv u v=M0 u v := by
    letI := G0
    rw [MassWeak.mass_apply,LocalMaximalitySourceShifted.mass_integral]
    apply integral_congr_ae
    filter_upwards [hvalues u,hvalues v] with p hu hp
    rw [hu,hp]
    change u.val p*v.val p=u.val p*v.val p
    rfl
  have hnorm (u : H0) : GradientForm.energy μ0 (D u)+MassWeak.mass μ0 values hv u u=‖u‖^2 := by
    letI := G0
    rw [he,hmass]
    have hn := LocalMaximalitySourceMeanZero.graph_norm_energy Γ0 h0 pr0 e0 ep0 sm0 hG0 A0 u
    change ‖u‖^2=M0 u u+D0 u u at hn
    linarith
  obtain ⟨Q,hQc,hQ,hrel,hs⟩ := LocalMaximalityShiftedGraph.admission μ0 D hD values hv hnorm
    (BeltramiEnergy.selected cover mu) k hk hk1 hmu hm cs hcs
  obtain ⟨F,hval,hMass,hMean,hK⟩ := LocalMaximalityCurveForms.forms_transport mu hc cover rho hr hbase phi hsmall
    pr0 prh sm0 smh hg0 hgh Γ0 Γh h0 hh e0 eh ep0 eph A0 Ah
  let ds := BeltramiEnergy.selected cover mu
  let nl := NonlinearForm.integralForm μ0 (NonlinearForm.deformedGradient D ds)
    (NonlinearForm.deformed_memLp D hD ds k hk hk1 hmu hm)
  have hdiag (u : H0) : Dh (F u) (F u)=nl u u := by
    rw [NonlinearForm.integralForm_diag,NonlinearForm.deformed_energy D ds k hk1 hm u]
    rw [(hK u u).2,NonlinearEnergy.energy]
    apply integral_congr_ae
    filter_upwards [hAE u] with p hp
    rw [hp]
    change K u u p=NonlinearEnergy.density (ds p)
      (LocalMaximalityCurveCoefficient.coefficient cover rho
        (fun q => LocalMaximalityModelMetric.tangentEquiv q (V u q)) p)
    rw [LocalMaximalityCurveCoefficient.coefficient_nonlinear cover rho hr hbase mu hc]
    exact (hbase p _ _).symm
  have hsymD (u v : H0) : Dh (F u) (F v)=Dh (F v) (F u) :=
    LocalMaximalitySourceRayleigh.energy_symmetric Γh hh prh eh eph smh hGH Ah _ _
  have hnl (u v : H0) : Dh (F u) (F v)=nl u v := by
    have hx := hdiag (u+v)
    simp only [map_add,LinearMap.add_apply] at hx
    rw [hsymD v u,NonlinearForm.integralForm_symm μ0 (NonlinearForm.deformedGradient D ds) _ v u] at hx
    have hu := hdiag u
    have hp := hdiag v
    linarith
  have hw (u v : H0) : Integrable (fun p => (cs*KernelForm.weight ds p)*u.val p*v.val p) μ0 ∧
      Q.form u v=Dh (F u) (F v)+∫ p,(cs*KernelForm.weight ds p)*u.val p*v.val p ∂μ0 := by
    have hae : (fun p => (cs*KernelForm.weight ds p)*values u p*values v p) =ᵐ[μ0]
        (fun p => (cs*KernelForm.weight ds p)*u.val p*v.val p) := by
      filter_upwards [hvalues u,hvalues v] with p hu hp
      rw [hu,hp]
    refine ⟨((hQ u v).1).congr hae,?_⟩
    rw [(hQ u v).2,← hnl u v,integral_congr_ae hae]
  have hbase (u : H0) : F0.form u u=GradientForm.energy μ0 (D u)+2*MassWeak.mass μ0 values hv u u := by
    letI := G0
    rw [LocalMaximalitySourceShifted.reference_apply,he,hmass]
  have hrelative (u : H0) : KernelForm.coercivity k cs*F0.form u u≤Q.form u u := by
    rw [hbase]
    exact hrel u
  have hs0 (u v : H0) : F0.form u v=F0.form v u := by
    letI := G0
    exact LocalMaximalitySourceShifted.reference_symmetric Γ0 h0 pr0 e0 ep0 sm0 hG0 A0 u v
  letI : IsFiniteMeasure μ0 := by
    letI := G0
    letI : CompactSpace (Ambient Γ0) := e0.symm.compactSpace
    letI := ThinPartUniformizingAction.finite_volume Γ0 h0 (ThinPartIsometryAnalytic.groups_analytic Γ0)
    change IsFiniteMeasure (ThinPartSourceVolume.metricVolume Γ0 h0 e0)
    rw [← ThinPartSourceVolume.map_metricVolume Γ0 h0 pr0 e0 ep0 sm0 hG0]
    infer_instance
  have hm2 : MemLp (fun p => ‖ds p‖^2) 2 μ0 := by
    apply MemLp.of_bound
      ((hmu.aemeasurable.norm.pow_const (2 : ℕ)).aestronglyMeasurable) (k^2)
    filter_upwards [hm] with p hp
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (ds p)]
  have hgamma := KernelForm.coercivity_pos k cs hk hk1 hcs
  refine ⟨hm2,D,hD,hAE,he,hbaseD,values,hv,hvalues,F,Q,hval,hK,hw,hQc,hrelative,hs,?_,
    ReferenceEnergyDual.solve_energy F0 Q _ hgamma hrelative,
    ReferenceEnergyDual.residual_energy F0 Q _ hgamma hrelative,
    ReferenceEnergyDual.reference_pairing F0 Q hs0 hs⟩
  intro f v
  have hh := Q.solve_weak (lf f) v
  rw [(hw _ _).2] at hh
  have hload : lf f v=∫ p,f p*v.val p ∂μ0 := by
    letI := G0
    exact (LocalMaximalitySourceShifted.load_apply Γ0 h0 pr0 e0 ep0 sm0 hG0 A0 f v).2
  rw [hload] at hh
  exact hh
end Bolza.LocalMaximalityCurveShifted
run_cmd do
  let i ← Lean.getConstInfo ``Bolza.LocalMaximalityCurveShifted.shifted_transport
  if i.type.hasSorry then Lean.throwError "shifted_transport: recovery in type"
  if let some e := i.value? then
    if e.hasSorry then Lean.throwError "shifted_transport: recovery in body"
