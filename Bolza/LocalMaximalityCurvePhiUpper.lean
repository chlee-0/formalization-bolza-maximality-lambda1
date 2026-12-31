/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityUpperLoad
public import Bolza.LocalMaximalitySourceConstant
public import Bolza.LocalMaximalityCurvePhiRange
public import Bolza.LocalMaximalityNegativeLoad
public import Bolza.LocalMaximalityCurvePhiOperator
public import Bolza.LocalMaximalityCurveConformalCurvature
public import Bolza.LocalMaximalityCurveWeakPositive
public import Bolza.LocalMaximalityCurvePhiH1
public import Bolza.LocalMaximalitySourceSmoothOperator
public import Bolza.LocalMaximalityCurveShifted
public import Bolza.LocalMaximalitySourceNegativeH1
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
namespace Bolza.LocalMaximalityCurvePhiUpper
attribute [local irreducible] LocalMaximalityCurveMetric.bundle
open Topology Set MeasureTheory Bundle Complex
open scoped Manifold ContDiff UpperHalfPlane ENNReal InnerProductSpace ComplexConjugate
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


theorem upper_transport
    (hhol : ∀ (i : Bool) (k : Kind),DifferentiableOn ℂ
      (fun z => (LocalMaximalityCurveRho.coordinate (g0 := g0) i k z : ℂ)*
        conj (LocalMaximalityCurveMu.chartValue mu i k z)) (chart i k).target)
    (A0 : ThinPartAmbientL2.Cover Γ0 h0) (Ah : ThinPartAmbientL2.Cover Γh hh)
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
          inner ℝ ((Q.operator-F0.operator) chi) (Q.inverse ((Q.operator-F0.operator) psi))) ∧
        (∀ u,∃ n : H0,
          (n.val : Space → ℝ)=ᵐ[μ0] (fun p => min (u.val p) 0) ∧
          (∀ᵐ p ∂μ0,V n p=if u.val p<0 then V u p else 0) ∧
          values n =ᵐ[μ0] (fun p => min (values u p) 0) ∧
          D n =ᵐ[μ0] (fun p => if values u p<0 then D u p else 0) ∧
          Q.form u n=Q.form n n) ∧
        (∀ f : Lp ℝ 2 μ0,(∀ᵐ p ∂μ0,0≤f p) →
          ∀ᵐ p ∂μ0,0≤(Q.solve (lf f)).val p) ∧
        ∃ p0 : H0, ∃ t : (ThinPartSourceOperator.laplace Γh hh prh eh eph smh hGH Ah).domain,
          (∀ᵐ p ∂μ0,p0.val p=phi p) ∧
          (∀ᵐ p ∂μH,t.val p=phi p) ∧
          ThinPartSourceOperator.h1Lift Γh hh prh eh eph smh hGH Ah t=F p0 ∧
          (∀ᵐ p ∂μH,ThinPartSourceOperator.laplace Γh hh prh eh eph smh hGH Ah t p=
            ThinPartSourceSmooth.laplacian Γh hh eh phi p) ∧
          (∀ v : H0,
            Integrable (fun p => ThinPartSourceSmooth.laplacian Γh hh eh phi p*(F v).val p) μH ∧
            Dh (F p0) (F v)=∫ p,ThinPartSourceSmooth.laplacian Γh hh eh phi p*(F v).val p ∂μH) ∧
          (∀ v : H0,
            Integrable (fun p => r p*(ThinPartSourceSmooth.laplacian Γh hh eh phi p*v.val p)) μ0 ∧
            Dh (F p0) (F v)=∫ p,r p*(ThinPartSourceSmooth.laplacian Γh hh eh phi p*v.val p) ∂μ0 ∧
            Q.form p0 v=(∫ p,r p*(ThinPartSourceSmooth.laplacian Γh hh eh phi p*v.val p) ∂μ0)+
              ∫ p,(cs*KernelForm.weight (BeltramiEnergy.selected cover mu) p)*p0.val p*v.val p ∂μ0)
 ∧
          (∀ᵐ p ∂μH,ThinPartSourceOperator.laplace Γh hh prh eh eph smh hGH Ah t p=1/r p-1) ∧
          (∀ v : H0,
            Integrable (fun p => (1/r p-1)*(F v).val p) μH ∧
            Dh (F p0) (F v)=∫ p,(1/r p-1)*(F v).val p ∂μH) ∧
          (∀ v : H0,
            Integrable (fun p => (1-r p)*v.val p) μ0 ∧
            Dh (F p0) (F v)=∫ p,(1-r p)*v.val p ∂μ0 ∧
            Q.form p0 v=(∫ p,(1-r p)*v.val p ∂μ0)+
              ∫ p,(cs*KernelForm.weight (BeltramiEnergy.selected cover mu) p)*p0.val p*v.val p ∂μ0)
 ∧
          (∀ᵐ p ∂μ0,0≤phi p) ∧ (∀ᵐ p ∂μ0,1≤Real.exp (2*phi p)) ∧
          (∀ᵐ p ∂μ0,1-‖BeltramiEnergy.selected cover mu p‖^2≤r p)

 ∧ (∀ᵐ p ∂μ0,phi p≤ -Real.log (1-k^2)/2) ∧
          (∀ᵐ p ∂μ0,Real.exp (2*phi p)≤1/(1-k^2))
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
  obtain ⟨hm2,D,hD,hAE,he,hbaseD,values,hv,hvalues,F,Q,hval,hK,hw,hQc,hrelative,hs,
      hweak,hsol,hres,hpair,hnegative,hpositive,p0,t,hp0,ht,hLift,hL,hweakphi,hbaseline,
      hLphysical,hweakphysical,hbaselinephysical,hPhi,hq,hDensity⟩ :=
    LocalMaximalityCurvePhiPhysical.nonnegative_transport (g0 := g0)
      mu hc cover rho hr hbase phi hsmall pr0 prh sm0 smh hg0 hgh
      Γ0 Γh h0 hh e0 eh ep0 eph hhol A0 Ah k hk hk1 cs hcs hmu hm
  let c : ℝ := -Real.log (1-k^2)/2
  have hd : 0<1-k^2 := by nlinarith [mul_pos (by linarith : 0<1-k) (by linarith : 0<1+k)]
  have hex : Real.exp (2*c)=(1-k^2)⁻¹ := by
    have he : 2*c= -Real.log (1-k^2) := by dsimp [c];ring
    rw [he,Real.exp_neg,Real.exp_log hd]
  have hcd : Real.exp (2*c)*(1-k^2)=1 := by rw [hex];exact inv_mul_cancel₀ hd.ne'
  let tc := ThinPartSourceSmooth.element Γh hh prh eh eph smh hGH Ah
    (fun _ : Space => c) contMDiff_const
  let ch := ThinPartSourceOperator.h1Lift Γh hh prh eh eph smh hGH Ah tc
  let c0 := F.symm ch
  have hcF : F c0=ch := F.apply_symm_apply ch
  have hcH : ∀ᵐ p ∂μH,ch.val p=c :=
    LocalMaximalitySourceConstant.constant_value Γh hh prh eh eph smh hGH Ah c
  have hc0H : ∀ᵐ p ∂μH,c0.val p=c := by
    filter_upwards [(hval c0).1,hcH] with p hp hc
    change (F c0).val p=c0.val p at hp
    rw [hcF] at hp
    exact hp.symm.trans hc
  obtain ⟨b1,b2,hb1,hb2,hforward,hback⟩ :=
    LocalMaximalityCurveDensityTransport.source_domination (g0 := g0)
      mu hc cover rho hr hbase phi hsmall pr0 prh sm0 smh hg0 hgh
      Γ0 Γh h0 hh e0 eh ep0 eph
  have hc0 : ∀ᵐ p ∂μ0,c0.val p=c :=
    (Measure.absolutelyContinuous_of_le_smul hback).ae_eq hc0H
  obtain ⟨n,hn,hGn,hvn,hDn,hQn⟩ := hnegative (c0-p0)
  have hMass :
      (∫ p,(cs*KernelForm.weight (BeltramiEnergy.selected cover mu) p)*(c0-p0).val p*n.val p ∂μ0)=
        ∫ p,(cs*KernelForm.weight (BeltramiEnergy.selected cover mu) p)*n.val p*n.val p ∂μ0 := by
    apply integral_congr_ae
    filter_upwards [hn] with p hp
    change n.val p=min ((c0-p0).val p) 0 at hp
    rw [hp]
    by_cases h : (c0-p0).val p≤0
    · rw [min_eq_left h]
    · rw [min_eq_right (le_of_not_ge h)]
      ring
  have hEraw : Dh (F (c0-p0)) (F n)=Dh (F n) (F n) := by
    have h1 := (hw (c0-p0) n).2
    have h2 := (hw n n).2
    rw [hMass] at h1
    linarith
  have hEc : Dh (F c0) (F n)=0 := by
    rw [hcF]
    exact LocalMaximalitySourceConstant.constant_weak Γh hh prh eh eph smh hGH Ah c (F n)
  have hI : (∫ p,(1-r p)*n.val p ∂μ0)≤0 := by
    rw [← (hbaselinephysical n).2.1]
    simp only [map_sub,LinearMap.sub_apply] at hEraw
    rw [hEc] at hEraw
    have hpos := LocalMaximalitySourceRayleigh.energy_nonneg Γh hh prh eh eph smh hGH Ah (F n)
    linarith
  have hnphi : (n.val : Space → ℝ)=ᵐ[μ0] fun p => min (c-phi p) 0 := by
    filter_upwards [hn,Lp.coeFn_sub c0.val p0.val,hc0,hp0] with p hn' hs' hc' hp'
    change n.val p=min ((c0.val-p0.val) p) 0 at hn'
    rw [hs'] at hn'
    simp only [Pi.sub_apply] at hn'
    rw [hc',hp'] at hn'
    exact hn'
  have hdelta : ∀ᵐ p ∂μ0,1-k^2≤1-‖BeltramiEnergy.selected cover mu p‖^2 := by
    filter_upwards [hm] with p hp
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (add_nonneg hk (norm_nonneg (BeltramiEnergy.selected cover mu p)))]
  have hUpper : ∀ᵐ p ∂μ0,phi p≤c :=
    LocalMaximalityUpperLoad.upper μ0 phi (fun p => 1-‖BeltramiEnergy.selected cover mu p‖^2)
      n.val c (1-k^2) hd hcd hdelta hnphi (hbaselinephysical n).1 hI
  have hqUpper : ∀ᵐ p ∂μ0,Real.exp (2*phi p)≤1/(1-k^2) := by
    filter_upwards [hUpper] with p hp
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp (by norm_num : 0≤(2:ℝ)))
    simpa only [hex,one_div] using he
  exact ⟨hm2,D,hD,hAE,he,hbaseD,values,hv,hvalues,F,Q,hval,hK,hw,hQc,hrelative,hs,
    hweak,hsol,hres,hpair,hnegative,hpositive,p0,t,hp0,ht,hLift,hL,hweakphi,hbaseline,
    hLphysical,hweakphysical,hbaselinephysical,hPhi,hq,hDensity,hUpper,hqUpper⟩

theorem pointwise_range
    (hhol : ∀ (i : Bool) (k : Kind),DifferentiableOn ℂ
      (fun z => (LocalMaximalityCurveRho.coordinate (g0 := g0) i k z : ℂ)*
        conj (LocalMaximalityCurveMu.chartValue mu i k z)) (chart i k).target)
    (A0 : ThinPartAmbientL2.Cover Γ0 h0) (Ah : ThinPartAmbientL2.Cover Γh hh)
    (k : ℝ) (hk : 0≤k) (hk1 : k<1)
    (cs : ℝ) (hcs : 0<cs)
    (hmu : AEStronglyMeasurable (BeltramiEnergy.selected cover mu) μ0)
    (hm : ∀ᵐ p ∂μ0,‖BeltramiEnergy.selected cover mu p‖≤k) :
    (sourceVolume g0 Γ0 h0 e0).IsOpenPosMeasure ∧
    (sourceVolume gH Γh hh eh).IsOpenPosMeasure ∧
    ∀ p,0≤phi p ∧ phi p≤ -Real.log (1-k^2)/2 ∧
      1≤Real.exp (2*phi p) ∧ Real.exp (2*phi p)≤1/(1-k^2) ∧
      1-‖BeltramiEnergy.selected cover mu p‖^2≤r p := by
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
  obtain ⟨hm2,D,hD,hAE,he,hbaseD,values,hv,hvalues,F,Q,hval,hK,hw,hQc,hrelative,hs,
      hweak,hsol,hres,hpair,hnegative,hpositive,p0,t,hp0,ht,hLift,hL,hweakphi,hbaseline,
      hLphysical,hweakphysical,hbaselinephysical,hPhi,hq,hDensity,hUpper,hqUpper⟩ :=
    upper_transport (g0 := g0)
      mu hc cover rho hr hbase phi hsmall pr0 prh sm0 smh hg0 hgh
      Γ0 Γh h0 hh e0 eh ep0 eph hhol A0 Ah k hk hk1 cs hcs hmu hm
  have hs0 := LocalMaximalityCurvePhiRange.source_fullSupport g0 Γ0 h0 pr0 e0 ep0 sm0 hg0
  have hsh := LocalMaximalityCurvePhiRange.source_fullSupport gH Γh hh prh eh eph smh hgh
  letI := hs0
  have hphi := LocalMaximalityCurvePhi.phi_smooth (g0 := g0)
    mu hc cover rho hr hbase phi hsmall pr0 prh sm0 smh hg0 hgh sp0 sph
  have hmin : (fun p => min (phi p) 0)=ᵐ[μ0] (0 : Space → ℝ) :=
    hPhi.mono fun p hp => min_eq_right hp
  have heq : (fun p => min (phi p) 0)=(0 : Space → ℝ) :=
    ((hphi.continuous.min continuous_const).ae_eq_iff_eq μ0 continuous_const).mp hmin
  have hmax : (fun p => max (phi p-(-Real.log (1-k^2)/2)) 0)=ᵐ[μ0] (0 : Space → ℝ) :=
    hUpper.mono fun p hp => max_eq_right (sub_nonpos.mpr hp)
  have heqMax : (fun p => max (phi p-(-Real.log (1-k^2)/2)) 0)=(0 : Space → ℝ) :=
    (((hphi.continuous.sub continuous_const).max continuous_const).ae_eq_iff_eq μ0 continuous_const).mp hmax
  refine ⟨hs0,hsh,?_⟩
  intro p
  have hp : 0≤phi p := by
    have he := congrFun heq p
    have hle := min_le_left (phi p) (0 : ℝ)
    rw [he] at hle
    exact hle
  have hu : phi p≤ -Real.log (1-k^2)/2 := by
    have he := congrFun heqMax p
    change max (phi p-(-Real.log (1-k^2)/2)) 0=0 at he
    have hle := le_max_left (phi p-(-Real.log (1-k^2)/2)) (0 : ℝ)
    rw [he] at hle
    linarith
  have hqp : 1≤Real.exp (2*phi p) := Real.one_le_exp (by linarith)
  have hd : 0<1-k^2 := by nlinarith [mul_pos (by linarith : 0<1-k) (by linarith : 0<1+k)]
  have hqu : Real.exp (2*phi p)≤1/(1-k^2) := by
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu (by norm_num : 0≤(2:ℝ)))
    have ha : 2*(-Real.log (1-k^2)/2)= -Real.log (1-k^2) := by ring
    rw [ha,Real.exp_neg,Real.exp_log hd] at he
    simpa only [one_div] using he
  refine ⟨hp,hu,hqp,hqu,?_⟩
  have hd' := InverseMetric.denominator_pos _ (hsmall p)
  change 1-‖BeltramiEnergy.selected cover mu p‖^2≤
    Real.exp (2*phi p)*(1-‖BeltramiEnergy.selected cover mu p‖^2)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hqp hd'.le
end Bolza.LocalMaximalityCurvePhiUpper
run_cmd do
  for n in [``Bolza.LocalMaximalityCurvePhiUpper.upper_transport,
      ``Bolza.LocalMaximalityCurvePhiUpper.pointwise_range] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
