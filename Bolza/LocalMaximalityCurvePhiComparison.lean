/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityCurvePhiSchur
public import Bolza.LocalMaximalityWeakComparison
public import Bolza.ConformalComparison
public import Bolza.DensityMass
public import Bolza.LocalMaximalitySourceCanonicalConstant
public import Bolza.LocalMaximalityCurvePhiMass
public import Bolza.LocalMaximalityGraphMass
public import Bolza.LocalMaximalityCurvePhiUpper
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
namespace Bolza.LocalMaximalityCurvePhiComparison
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


set_option profiler true in
set_option trace.profiler true in
set_option trace.profiler.threshold 500 in
theorem comparison_transport
    (hhol : ∀ (i : Bool) (k : Kind),DifferentiableOn ℂ
      (fun z => (LocalMaximalityCurveRho.coordinate (g0 := g0) i k z : ℂ)*
        conj (LocalMaximalityCurveMu.chartValue mu i k z)) (chart i k).target)
    (A0 : ThinPartAmbientL2.Cover Γ0 h0) (Ah : ThinPartAmbientL2.Cover Γh hh)
    (k : ℝ) (hk : 0≤k) (hk1 : k<1)
    (cs : ℝ) (hcs : 0<cs)
    (hmu : AEStronglyMeasurable (BeltramiEnergy.selected cover mu) μ0)
    (hm : ∀ᵐ p ∂μ0,‖BeltramiEnergy.selected cover mu p‖≤k)
    (hcs_eq : cs=ConformalComparison.secant (-Real.log (1-k^2)/2)) :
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
  let one0 := LocalMaximalitySourceRayleigh.one Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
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
  let Mh := LocalMaximalitySourceRayleigh.massForm Γh hh prh eh eph smh hGH Ah
  let oneH := LocalMaximalitySourceRayleigh.one Γh hh prh eh eph smh hGH Ah
  let lambdaH := ThinPartIntrinsicSpectrum.lambda1 (M := Space)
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
 ∧ (∀ u v : H0,
            Integrable (fun p => r p*(u.val p*v.val p)) μ0 ∧
            Mh (F u) (F v)=∫ p,r p*(u.val p*v.val p) ∂μ0) ∧
          (∀ u : H0,Integrable (fun p => r p*u.val p) μ0 ∧
            (∫ p,(F u).val p ∂μH)=∫ p,r p*u.val p ∂μ0) ∧
          ∃ W : H0 →L[ℝ] H0 →L[ℝ] ℝ,‖W‖≤1 ∧
            (∀ u v : H0,Integrable (fun p => KernelForm.weight (BeltramiEnergy.selected cover mu) p*u.val p*v.val p) μ0 ∧
              W u v=∫ p,KernelForm.weight (BeltramiEnergy.selected cover mu) p*u.val p*v.val p ∂μ0) ∧
            (∀ u v : H0,W u v=W v u) ∧
            (∀ u : H0,(1-k^2)*M0 u u≤W u u ∧ W u u≤Mh (F u) (F u)) ∧
            (∀ u : H0,u≠0 → 0<W u u) ∧ 0<W one0 one0
 ∧ F one0=oneH ∧ (∀ᵐ p ∂μH,(F one0).val p=1) ∧
          (∀ v : Hh,Dh (F one0) v=0) ∧
          (∀ v : Hh,Mh (F one0) v=∫ p,v.val p ∂μH) ∧
          (∀ u : H0,SchurMass.form W.toLinearMap₁₂ one0 u u≤
            SchurMass.form Mh oneH (F u) (F u)) ∧
          (∀ Λ : ℝ,0<Λ → ∀ u : H0,
            Dh (F u) (F u)-Λ*SchurMass.form W.toLinearMap₁₂ one0 u u<0 → lambdaH<Λ) ∧
          (∀ (n : ℕ) (Λ : ℝ),0<Λ → ∀ trial : Fin n → H0,
            (∑ i,(Dh (F (trial i)) (F (trial i))-
              Λ*SchurMass.form W.toLinearMap₁₂ one0 (trial i) (trial i)))<0 → lambdaH<Λ)
 ∧ ∃ f : Lp ℝ 2 μ0,
          (∀ᵐ p ∂μ0,f p=‖BeltramiEnergy.selected cover mu p‖^2) ∧
          let h := Q.solve (lf f)
          (∀ v : H0,Integrable (fun p => ‖BeltramiEnergy.selected cover mu p‖^2*v.val p) μ0 ∧
            Q.form h v=∫ p,‖BeltramiEnergy.selected cover mu p‖^2*v.val p ∂μ0) ∧
          (∀ v : H0,Integrable (fun p => ConformalComparison.density
              (‖BeltramiEnergy.selected cover mu p‖^2) (phi p) cs*v.val p) μ0 ∧
            Q.form p0 v=∫ p,ConformalComparison.density
              (‖BeltramiEnergy.selected cover mu p‖^2) (phi p) cs*v.val p ∂μ0) ∧
          (∀ᵐ p ∂μ0,0≤h.val p ∧ h.val p≤phi p) ∧
          (∀ᵐ p ∂μ0,
            1-k^2≤KernelForm.weight (BeltramiEnergy.selected cover mu) p*(1+2*h.val p) ∧
            KernelForm.weight (BeltramiEnergy.selected cover mu) p*(1+2*h.val p)≤1+2*(-Real.log (1-k^2)/2) ∧
            KernelForm.weight (BeltramiEnergy.selected cover mu) p*(1+2*h.val p)≤r p)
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
  let one0 := LocalMaximalitySourceRayleigh.one Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let lf := LocalMaximalitySourceShifted.load Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let V := fun (u : H0) p => ThinPartSourceH1.gradient Γ0 h0 pr0 e0 ep0 sm0 hG0 A0 u p
  let base_load_apply := LocalMaximalitySourceShifted.load_apply Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  letI := GH
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle prh smh hGH sph
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : Space => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let Hh := ThinPartSourceH1.ScalarH1 Γh hh prh eh eph smh hGH Ah
  letI : NormedAddCommGroup Hh := ThinPartSourceH1.scalarNormedGroup Γh hh prh eh eph smh hGH Ah
  letI : NormedSpace ℝ Hh := ThinPartSourceH1.scalarNormedSpace Γh hh prh eh eph smh hGH Ah
  let Dh := LocalMaximalitySourceRayleigh.energyForm Γh hh prh eh eph smh hGH Ah
  let Mh := LocalMaximalitySourceRayleigh.massForm Γh hh prh eh eph smh hGH Ah
  let oneH := LocalMaximalitySourceRayleigh.one Γh hh prh eh eph smh hGH Ah
  let lambdaH := ThinPartIntrinsicSpectrum.lambda1 (M := Space)
  let K := fun (u v : H0) p => FrameChange.assembledMetric cover rho p
    (InverseMetric.actual mu cover p (LocalMaximalityModelMetric.tangentEquiv p (V u p)))
    (LocalMaximalityModelMetric.tangentEquiv p (V v p))
  obtain ⟨hm2,D,hD,hAE,he,hbaseD,values,hv,hvalues,F,Q,hval,hK,hw,hQc,hrelative,hs,
      hweak,hsol,hres,hpair,hnegative,hpositive,p0,t,hp0,ht,hLift,hL,hweakphi,hbaseline,
      hLphysical,hweakphysical,hbaselinephysical,hPhi,hq,hDensity,hUpper,hqUpper,
      hMass,hMean,W,hWNorm,hWRaw,hSymm,hCompare,hStrict,hOne,
      hFone,hFoneAE,hZero,hMoment,hCentered,hDecrease,hTrace⟩ :=
    LocalMaximalityCurvePhiSchur.schur_transport (g0 := g0)
      mu hc cover rho hr hbase phi hsmall pr0 prh sm0 smh hg0 hgh
      Γ0 Γh h0 hh e0 eh ep0 eph hhol A0 Ah k hk hk1 cs hcs hmu hm
  let m : Space → ℝ := fun p => ‖BeltramiEnergy.selected cover mu p‖^2
  let f : Lp ℝ 2 μ0 := hm2.toLp m
  let h : H0 := Q.solve (lf f)
  let density : Space → ℝ := fun p => ConformalComparison.density (m p) (phi p) cs
  have hfAE : ∀ᵐ p ∂μ0,f p=m p := hm2.coeFn_toLp
  have hfpos : ∀ᵐ p ∂μ0,0≤f p := by
    filter_upwards [hfAE] with p hp
    rw [hp]
    exact sq_nonneg _
  have hhpos : ∀ᵐ p ∂μ0,0≤h.val p := hpositive f hfpos
  have hload (v : H0) : Integrable (fun p => m p*v.val p) μ0 ∧
      Q.form h v=∫ p,m p*v.val p ∂μ0 := by
    have heq : (fun p => f p*v.val p)=ᵐ[μ0] (fun p => m p*v.val p) := by
      filter_upwards [hfAE] with p hp
      rw [hp]
    refine ⟨(base_load_apply f v).1.congr heq,?_⟩
    exact (Q.solve_weak (lf f) v).trans ((base_load_apply f v).2.trans (integral_congr_ae heq))
  have hraw (v : H0) : Integrable (fun p => density p*v.val p) μ0 ∧
      Q.form p0 v=∫ p,density p*v.val p ∂μ0 := by
    have heq : (fun p => (1-r p)*v.val p+
        (cs*KernelForm.weight (BeltramiEnergy.selected cover mu) p)*p0.val p*v.val p)
        =ᵐ[μ0] (fun p => density p*v.val p) := by
      filter_upwards [hp0] with p hp
      rw [hp]
      dsimp [density,m,ConformalComparison.density,KernelForm.weight,
        LocalMaximalityCurveVolume.areaRatio,LocalMaximalityCurveMetric.weight]
      ring
    refine ⟨((hbaselinephysical v).1.add (hw p0 v).1).congr heq,?_⟩
    rw [(hbaselinephysical v).2.2,← integral_add (hbaselinephysical v).1 (hw p0 v).1]
    exact integral_congr_ae heq
  have hweakDensity (v : H0) : Integrable (fun p => density p*values v p) μ0 ∧
      Q.form p0 v=∫ p,density p*values v p ∂μ0 := by
    have heq : (fun p => density p*v.val p)=ᵐ[μ0] (fun p => density p*values v p) := by
      filter_upwards [hvalues v] with p hp
      rw [hp]
    exact ⟨(hraw v).1.congr heq,(hraw v).2.trans (integral_congr_ae heq)⟩
  have hweakLoad (v : H0) : Integrable (fun p => m p*values v p) μ0 ∧
      Q.form h v=∫ p,m p*values v p ∂μ0 := by
    have heq : (fun p => m p*v.val p)=ᵐ[μ0] (fun p => m p*values v p) := by
      filter_upwards [hvalues v] with p hp
      rw [hp]
    exact ⟨(hload v).1.congr heq,(hload v).2.trans (integral_congr_ae heq)⟩
  have hk2 : k^2<1 := by nlinarith [mul_pos (sub_pos.mpr hk1) (by linarith : 0<1+k)]
  have hb : 0≤ -Real.log (1-k^2)/2 := by
    have hl : Real.log (1-k^2)≤0 := Real.log_nonpos (by linarith) (by nlinarith [sq_nonneg k])
    linarith
  have hordered : ∀ᵐ p ∂μ0,m p≤density p := by
    filter_upwards [hPhi,hUpper] with p hp hu
    dsimp [density]
    rw [hcs_eq]
    exact ConformalComparison.density_ge hb hp hu (by dsimp [m];nlinarith [hsmall p,norm_nonneg (BeltramiEnergy.selected cover mu p)])
  have hnegative' (u : H0) : ∃ n : H0,
      (∀ᵐ p ∂μ0,values n p=min (values u p) 0) ∧ Q.form u n=Q.form n n := by
    obtain ⟨n,hn,hg,hnv,hnd,hqn⟩ := hnegative u
    exact ⟨n,hnv,hqn⟩
  have hle := LocalMaximalityWeakComparison.comparison μ0 values Q hnegative'
    p0 h density m hweakDensity hweakLoad hordered
  have hbounds : ∀ᵐ p ∂μ0,0≤h.val p ∧ h.val p≤phi p := by
    filter_upwards [hle,hvalues h,hvalues p0,hp0,hhpos] with p hp hh' hp' hphi hp0'
    rw [hh',hp',hphi] at hp
    exact ⟨hp0',hp⟩
  have hminor : ∀ᵐ p ∂μ0,
      1-k^2≤KernelForm.weight (BeltramiEnergy.selected cover mu) p*(1+2*h.val p) ∧
      KernelForm.weight (BeltramiEnergy.selected cover mu) p*(1+2*h.val p)≤1+2*(-Real.log (1-k^2)/2) ∧
      KernelForm.weight (BeltramiEnergy.selected cover mu) p*(1+2*h.val p)≤r p := by
    have hbds : ∀ᵐ p ∂μ0,0≤h.val p ∧ h.val p≤ -Real.log (1-k^2)/2 := by
      filter_upwards [hbounds,hUpper] with p hp hu
      exact ⟨hp.1,hp.2.trans hu⟩
    have hd := DensityMass.minor_bounds μ0 (BeltramiEnergy.selected cover mu)
      (fun p => h.val p) k (-Real.log (1-k^2)/2) hk hk1 hm hbds
    filter_upwards [hd,hbounds] with p hd' hp
    refine ⟨hd'.1,hd'.2,?_⟩
    have hmp : m p≤1 := by dsimp [m];nlinarith [hsmall p,norm_nonneg (BeltramiEnergy.selected cover mu p)]
    simpa only [KernelForm.weight,LocalMaximalityCurveVolume.areaRatio,
      LocalMaximalityCurveMetric.weight,mul_comm] using
      (ConformalComparison.density_minorant hmp hp.2)
  exact ⟨hm2,D,hD,hAE,he,hbaseD,values,hv,hvalues,F,Q,hval,hK,hw,hQc,hrelative,hs,
    hweak,hsol,hres,hpair,hnegative,hpositive,p0,t,hp0,ht,hLift,hL,hweakphi,hbaseline,
    hLphysical,hweakphysical,hbaselinephysical,hPhi,hq,hDensity,hUpper,hqUpper,
    hMass,hMean,W,hWNorm,hWRaw,hSymm,hCompare,hStrict,hOne,
    hFone,hFoneAE,hZero,hMoment,hCentered,hDecrease,hTrace,
    f,hfAE,hload,hraw,hbounds,hminor⟩
end Bolza.LocalMaximalityCurvePhiComparison
run_cmd do
  let i ← Lean.getConstInfo ``Bolza.LocalMaximalityCurvePhiComparison.comparison_transport
  if i.type.hasSorry then Lean.throwError "recovery in type"
  if let some e := i.value? then
    if e.hasSorry then Lean.throwError "recovery in body"
