/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityCurvePhiComparison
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
namespace Bolza.LocalMaximalityCurvePhiMinorant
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


theorem minorant_transport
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
 ∧ ∃ W2 : H0 →L[ℝ] H0 →L[ℝ] ℝ,
          ‖W2‖≤1+2*(-Real.log (1-k^2)/2) ∧
          (∀ u v : H0,Integrable (fun p => KernelForm.weight (BeltramiEnergy.selected cover mu) p*
              (1+2*h.val p)*u.val p*v.val p) μ0 ∧
            W2 u v=∫ p,KernelForm.weight (BeltramiEnergy.selected cover mu) p*
              (1+2*h.val p)*u.val p*v.val p ∂μ0) ∧
          (∀ u v : H0,W2 u v=W2 v u) ∧
          (∀ u : H0,W u u≤W2 u u ∧ W2 u u≤Mh (F u) (F u)) ∧
          (∀ u : H0,u≠0 → 0<W2 u u) ∧ 0<W2 one0 one0 ∧
          (∀ u : H0,SchurMass.form W.toLinearMap₁₂ one0 u u≤
              SchurMass.form W2.toLinearMap₁₂ one0 u u ∧
            SchurMass.form W2.toLinearMap₁₂ one0 u u≤SchurMass.form Mh oneH (F u) (F u)) ∧
          (∀ Λ : ℝ,0<Λ → ∀ u : H0,
            Dh (F u) (F u)-Λ*SchurMass.form W2.toLinearMap₁₂ one0 u u<0 → lambdaH<Λ) ∧
          (∀ (n : ℕ) (Λ : ℝ),0<Λ → ∀ trial : Fin n → H0,
            (∑ i,(Dh (F (trial i)) (F (trial i))-
              Λ*SchurMass.form W2.toLinearMap₁₂ one0 (trial i) (trial i)))<0 → lambdaH<Λ)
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
  let base_value_bound := LocalMaximalitySourceShifted.value_bound Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let base_mass_diag := LocalMaximalitySourceRayleigh.mass_diag Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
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
      hFone,hFoneAE,hZero,hMoment,hCentered,hDecrease,hTrace,
      f,hfAE,hload,hraw,hbounds,hminor⟩ :=
    LocalMaximalityCurvePhiComparison.comparison_transport (g0 := g0)
      mu hc cover rho hr hbase phi hsmall pr0 prh sm0 smh hg0 hgh
      Γ0 Γh h0 hh e0 eh ep0 eph hhol A0 Ah k hk hk1 cs hcs hmu hm hcs_eq
  let h : H0 := Q.solve (lf f)
  let b : ℝ := -Real.log (1-k^2)/2
  let coefficient : Space → ℝ := fun p =>
    KernelForm.weight (BeltramiEnergy.selected cover mu) p*(1+2*h.val p)
  have hk2 : k^2<1 := by nlinarith [mul_pos (sub_pos.mpr hk1) (by linarith : 0<1+k)]
  have hb : 0≤b := by
    have hl : Real.log (1-k^2)≤0 := Real.log_nonpos (by linarith) (by nlinarith [sq_nonneg k])
    dsimp [b];linarith
  have hCoeffM : AEStronglyMeasurable coefficient μ0 := by
    have hd : AEStronglyMeasurable (KernelForm.weight (BeltramiEnergy.selected cover mu)) μ0 := by
      simpa only [one_mul] using KernelForm.weight_measurable μ0 (BeltramiEnergy.selected cover mu) hmu 1
    exact hd.mul (aestronglyMeasurable_const.add
      (aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable h.val)))
  have hCoeffB : ∀ᵐ p ∂μ0,|coefficient p|≤1+2*b := by
    filter_upwards [hminor] with p hp
    rw [abs_of_nonneg (by change 0≤coefficient p;dsimp [coefficient];linarith [hp.1])]
    exact hp.2.1
  have hMassValues (u v : H0) : MassWeak.mass μ0 values hv u v=M0 u v := by
    rw [MassWeak.mass_apply]
    change (∫ p,values u p*values v p ∂μ0)=inner ℝ u.val v.val
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hvalues u,hvalues v] with p hu hv'
    simp [hu,hv',RCLike.inner_apply,mul_comm]
  have hInclusion (u : H0) : Real.sqrt (MassWeak.mass μ0 values hv u u)≤‖u‖ := by
    rw [hMassValues u u,base_mass_diag u]
    simpa only [Real.sqrt_sq_eq_abs,abs_norm] using base_value_bound u
  let W2 := LocalMaximalityGraphMass.bounded μ0 values hv coefficient (1+2*b)
    (by linarith) hCoeffM hCoeffB hInclusion
  have hW2Norm : ‖W2‖≤1+2*b := LocalMaximalityGraphMass.bounded_norm_le
    μ0 values hv coefficient (1+2*b) (by linarith) hCoeffM hCoeffB hInclusion
  have hW2Raw (u v : H0) : Integrable (fun p => coefficient p*u.val p*v.val p) μ0 ∧
      W2 u v=∫ p,coefficient p*u.val p*v.val p ∂μ0 := by
    have hi := MassCoefficient.integrable_product μ0 values hv coefficient (1+2*b) hCoeffM hCoeffB u v
    have heq : (fun p => coefficient p*values u p*values v p)=ᵐ[μ0]
        (fun p => coefficient p*u.val p*v.val p) := by
      filter_upwards [hvalues u,hvalues v] with p hu hv'
      rw [hu,hv']
    refine ⟨hi.congr heq,?_⟩
    rw [LocalMaximalityGraphMass.bounded_apply]
    exact integral_congr_ae heq
  have hSymm2 (u v : H0) : W2 u v=W2 v u := by
    rw [(hW2Raw u v).2,(hW2Raw v u).2]
    apply integral_congr_ae
    filter_upwards [] with p
    ring
  have hOldLE (u : H0) : W u u≤W2 u u := by
    rw [(hWRaw u u).2,(hW2Raw u u).2]
    apply integral_mono_ae (hWRaw u u).1 (hW2Raw u u).1
    filter_upwards [hbounds] with p hp
    have hd : 0≤KernelForm.weight (BeltramiEnergy.selected cover mu) p := by
      unfold KernelForm.weight
      nlinarith [hsmall p,norm_nonneg (BeltramiEnergy.selected cover mu p)]
    have hc' : KernelForm.weight (BeltramiEnergy.selected cover mu) p≤coefficient p := by
      dsimp [coefficient]
      nlinarith [mul_nonneg hd hp.1]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hc' (mul_self_nonneg (u.val p))
  have hTargetLE (u : H0) : W2 u u≤Mh (F u) (F u) := by
    rw [(hW2Raw u u).2,(hMass u u).2]
    apply integral_mono_ae (hW2Raw u u).1 (hMass u u).1
    filter_upwards [hminor] with p hp
    have hcp : coefficient p≤r p := by
      simpa only [coefficient,h] using hp.2.2
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcp (mul_self_nonneg (u.val p))
  have hStrict2 (u : H0) (hu : u≠0) : 0<W2 u u := (hStrict u hu).trans_le (hOldLE u)
  have hOne2 : 0<W2 one0 one0 := hOne.trans_le (hOldLE one0)
  let Wh2 : Hh →ₗ[ℝ] Hh →ₗ[ℝ] ℝ := W2.toLinearMap₁₂.compl₁₂ F.symm.toLinearMap F.symm.toLinearMap
  have hWh2 (v w : Hh) : Wh2 v w=W2 (F.symm v) (F.symm w) := rfl
  have hInvOne : F.symm oneH=one0 := by
    calc
      _ = F.symm (F one0) := congrArg (fun v : Hh => F.symm v)
        (show oneH=F one0 from hFone.symm)
      _ = one0 := F.symm_apply_apply one0
  have hWhSymm (v w : Hh) : Wh2 v w=Wh2 w v := hSymm2 _ _
  have hWhOne : 0<Wh2 oneH oneH := by rw [hWh2,hInvOne];exact hOne2
  have hWhDom (v : Hh) : Wh2 v v≤Mh v v := by
    rw [hWh2]
    simpa only [F.apply_symm_apply] using hTargetLE (F.symm v)
  have hSchur2 (u : H0) : SchurMass.form Wh2 oneH (F u) (F u)=
      SchurMass.form W2.toLinearMap₁₂ one0 u u := by
    rw [SchurMass.form_apply Wh2 oneH hWhSymm hWhOne.ne',
      SchurMass.form_apply W2.toLinearMap₁₂ one0 hSymm2 hOne2.ne']
    change W2 (F.symm (F u)) (F.symm (F u))-
      W2 (F.symm oneH) (F.symm (F u))*W2 (F.symm oneH) (F.symm (F u))/
        W2 (F.symm oneH) (F.symm oneH)=W2 u u-W2 one0 u*W2 one0 u/W2 one0 one0
    simp only [hInvOne,F.symm_apply_apply]
  have hCentered2 (u : H0) : SchurMass.form W.toLinearMap₁₂ one0 u u≤
      SchurMass.form W2.toLinearMap₁₂ one0 u u ∧
      SchurMass.form W2.toLinearMap₁₂ one0 u u≤SchurMass.form Mh oneH (F u) (F u) := by
    constructor
    · exact SchurMass.form_mono W.toLinearMap₁₂ W2.toLinearMap₁₂ one0 hSymm hOne hOldLE u
    · rw [← hSchur2 u]
      exact SchurMass.form_mono Wh2 Mh oneH hWhSymm hWhOne hWhDom (F u)
  have hDecrease2 (Λ : ℝ) (hΛ : 0<Λ) (u : H0)
      (hd : Dh (F u) (F u)-Λ*SchurMass.form W2.toLinearMap₁₂ one0 u u<0) : lambdaH<Λ := by
    apply LocalMaximalitySourceRayleigh.strict_decrease Γh hh prh eh eph smh hGH Ah
      Wh2 hWhSymm hWhOne hWhDom Λ hΛ (F u)
    rw [hSchur2 u]
    exact hd
  have hTrace2 (n : ℕ) (Λ : ℝ) (hΛ : 0<Λ) (trial : Fin n → H0)
      (ht : (∑ i,(Dh (F (trial i)) (F (trial i))-
        Λ*SchurMass.form W2.toLinearMap₁₂ one0 (trial i) (trial i)))<0) : lambdaH<Λ := by
    apply LocalMaximalitySourceRayleigh.strict_decrease_of_trace Γh hh prh eh eph smh hGH Ah
      Wh2 hWhSymm hWhOne hWhDom Λ hΛ (fun i : Fin n => F (trial i))
    change (∑ i : Fin n,(Dh (F (trial i)) (F (trial i))-
      Λ*SchurMass.form Wh2 oneH (F (trial i)) (F (trial i))))<0
    calc
      _ = ∑ i : Fin n,(Dh (F (trial i)) (F (trial i))-
          Λ*SchurMass.form W2.toLinearMap₁₂ one0 (trial i) (trial i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hSchur2 (trial i)]
      _ < 0 := ht
  refine ⟨hm2,D,hD,hAE,he,hbaseD,values,hv,hvalues,F,Q,hval,hK,hw,hQc,hrelative,hs,
    hweak,hsol,hres,hpair,hnegative,hpositive,p0,t,hp0,ht,hLift,hL,hweakphi,hbaseline,
    hLphysical,hweakphysical,hbaselinephysical,hPhi,hq,hDensity,hUpper,hqUpper,
    hMass,hMean,W,hWNorm,hWRaw,hSymm,hCompare,hStrict,hOne,
    hFone,hFoneAE,hZero,hMoment,hCentered,hDecrease,hTrace,
    f,hfAE,hload,hraw,hbounds,hminor,W2,hW2Norm,hW2Raw,hSymm2,?_,hStrict2,hOne2,
    hCentered2,hDecrease2,hTrace2⟩
  intro u
  exact ⟨hOldLE u,hTargetLE u⟩
end Bolza.LocalMaximalityCurvePhiMinorant
run_cmd do
  let i ← Lean.getConstInfo ``Bolza.LocalMaximalityCurvePhiMinorant.minorant_transport
  if i.type.hasSorry then Lean.throwError "recovery in type"
  if let some e := i.value? then
    if e.hasSorry then Lean.throwError "recovery in body"
