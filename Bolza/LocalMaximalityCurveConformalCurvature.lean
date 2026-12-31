/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityCurveConformalOutput
public import Bolza.LocalMaximalityCurveUnscaledMetric
public import Bolza.LocalMaximalityConformalConnection
public import Bolza.LocalMaximalityChartHessian
public import Bolza.LocalMaximalityConformalOutput
public import Bolza.LocalMaximalityConformalCurvature
public import Bolza.LocalMaximalityCurveVolume
public import Bolza.LocalMaximalityCurveHessian
public import Bolza.LocalMaximalityCurveGaussian
public import Bolza.LocalMaximalityCurveConformal
public import Bolza.ThinPartSourceSmooth
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurveConformalCurvature
open Topology Set Filter Bundle Complex
open scoped Manifold ContDiff UpperHalfPlane ComplexConjugate
open GluedCurve CurveAtlas ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts

local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
variable (mu : ∀ i k,FrameRegularity.Patch i k → ℂ) (hc : BeltramiEnergy.Compatible mu)
  (cover : MeasurableFrame.Cover)
variable [g0 : RiemannianBundle (fun p : Space => TangentSpace C p)]
  (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
  (hr : FrameChange.Compatible rho)
  (hbase : ∀ p (v w : TangentSpace C p),g0.g.inner p v w=FrameChange.assembledMetric cover rho p v w)
  (phi : Space → ℝ) (hsmall : ∀ p,‖BeltramiEnergy.selected cover mu p‖<1)

variable (Γ0 Γh : Subgroup (ℍ ≃ᵢ ℍ)) (pr0 prh : ℍ → Space)
  (e0 : Ambient Γ0 ≃ₜ Space) (eh : Ambient Γh ≃ₜ Space)
  (ep0 : ∀ z,e0 (ambientProjection Γ0 z)=pr0 z)
  (eph : ∀ z,eh (ambientProjection Γh z)=prh z)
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
variable (hh : LocalDisjoint Γh)
open LocalMaximalityChartFields LocalMaximalityCurveTensorAction
include phi hc hr hbase hsmall ep0 eph sm0 smh hg0 hgh in
/-- Retain ONE prior actual conformal witness, derive the curvature numerator from actual domains and Hessian symmetry, then obtain literal physical phi equation from actual target curvature and a separate intrinsic Gaussian law. No independent gauges are identified. -/
theorem curvature_transport :
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  let GH := LocalMaximalityModelMetric.bundle (gC :=
    LocalMaximalityCurveMetric.bundle (g0 := g0) mu hc cover phi hsmall)
  let GU := LocalMaximalityCurveUnscaledMetric.unscaled (g0 := g0) mu hc cover hsmall
  ∃ hT : letI := GH;IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p),
  ∃ hU : letI := GU;IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p),
    letI := GH
    letI := hT
    let curvH := ThinPartConnectionTransport.curvature Space
    let V : (p : Space) → TangentSpace P p := ThinPartSourceSmooth.gradient Γh hh eh phi
    let q := fun p => Real.exp (2*phi p)
    let ell := mvfderiv P phi
    let G : (p : Space) → TangentSpace P p := fun p => q p • V p
    ContMDiff P (P).tangent 1 (fun p => (⟨p,V p⟩ : TangentBundle P Space)) ∧
    ContMDiff P (P).tangent 1 (fun p => (⟨p,G p⟩ : TangentBundle P Space)) ∧
    (∀ p U,GU.g.inner p (G p) U=ell p U) ∧
    letI := GU
    letI := hU
    let covU := ThinPartConnectionTransport.connection Space
    let curvU := ThinPartConnectionTransport.curvature Space
    let corr := fun p => LocalMaximalityConformalCorrection.correction (ell p) (G p)
    let cov := LocalMaximalityConformalConnection.conformal ell G
    letI := GH
    letI := hT
    cov.IsMetricCompatible ∧ cov.torsion=0 ∧ cov.IsLeviCivitaConnection ∧
    (∀ (Y : (p : Space) → TangentSpace P p) (p : Space),
      MDifferentiableAt P (P).tangent (fun r => (⟨r,Y r⟩ : TangentBundle P Space)) p →
      cov Y p=ThinPartConnectionTransport.connection Space Y p) ∧
    (∀ (Y : (p : Space) → TangentSpace P p) (p : Space),
      MDifferentiableAt P (P).tangent (fun r => (⟨r,Y r⟩ : TangentBundle P Space)) p →
      ∀ X : TangentSpace P p,
        ThinPartConnectionTransport.connection Space Y p X=covU Y p X+
          (ell p X • Y p+ell p (Y p) • X-GU.g.inner p (Y p) X • G p)) ∧
    (∀ p,LinearMap.trace ℝ (TangentSpace P p) (covU G p).toLinearMap=
      q p*LinearMap.trace ℝ (TangentSpace P p) (ThinPartConnectionTransport.connection Space V p).toLinearMap) ∧
    (∀ p,LinearMap.trace ℝ (TangentSpace P p) (covU G p).toLinearMap=
      -q p*ThinPartSourceSmooth.laplacian Γh hh eh phi p) ∧
    (∀ (i : Bool) (k : Kind) (p : Space),p∈(chart i k).source → ∀ v w : ℂ,
      GU.g.inner p (covU G p (LocalMaximalityChartFields.field (chart i k) v p))
        (LocalMaximalityChartFields.field (chart i k) w p)=
      GU.g.inner p (covU G p (LocalMaximalityChartFields.field (chart i k) w p))
        (LocalMaximalityChartFields.field (chart i k) v p)) ∧
    (∀ (hhol : ∀ (i : Bool) (k : Kind),DifferentiableOn ℂ
      (fun z => (LocalMaximalityCurveRho.coordinate (g0 := g0) i k z : ℂ)*
        conj (LocalMaximalityCurveMu.chartValue mu i k z)) (chart i k).target),
      ∀ (i : Bool) (k : Kind) (f : ℂ → ℂ),ContDiffOn ℝ ∞ f (chart i k).target →
        ∀ p∈(chart i k).source,∀ (Y : (q : Space) → TangentSpace P q),
          MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P Space)) p →
          let Z : (q : Space) → TangentSpace P q := fun r => field (chart i k) (f ((chart i k) r)) r
          MDifferentiableAt P (P).tangent
            (fun q => (⟨q,covU Z q (Y q)⟩ : TangentBundle P Space)) p ∧
          MDifferentiableAt P (P).tangent
            (fun q => (⟨q,corr q (Z q) (Y q)⟩ : TangentBundle P Space)) p ∧
          MDifferentiableAt P (P).tangent
            (fun q => (⟨q,ThinPartConnectionTransport.connection Space Z q (Y q)⟩ : TangentBundle P Space)) p) ∧
    (∀ (hhol : ∀ (i : Bool) (k : Kind),DifferentiableOn ℂ
      (fun z => (LocalMaximalityCurveRho.coordinate (g0 := g0) i k z : ℂ)*
        conj (LocalMaximalityCurveMu.chartValue mu i k z)) (chart i k).target),
      (∀ (i : Bool) (k : Kind) (p : Space),p∈(chart i k).source →
        let E0 := field (chart i k) 1
        let E1 := field (chart i k) Complex.I
        let D := GU.g.inner p (E0 p) (E0 p)*GU.g.inner p (E1 p) (E1 p)-
          (GU.g.inner p (E0 p) (E1 p))^2
        GH.g.inner p (curvH E0 E1 E1 p) (E0 p)=
          q p*GU.g.inner p (curvU E0 E1 E1 p) (E0 p)-
          q p*D*LinearMap.trace ℝ (TangentSpace P p) (covU G p).toLinearMap) ∧
      ∀ p,ThinPartSourceSmooth.laplacian Γh hh eh phi p=
        1/LocalMaximalityCurveVolume.areaRatio mu cover phi p-1) := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  let gR0 := LocalMaximalityModelMetric.bundle (gC := g0)
  letI := gR0
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr0 sm0
    (LocalMaximalityCurveDensityRegularity.cover_isometry g0 pr0 sm0 hg0)
    (LocalMaximalityCurveDensityTransport.sourceCover_surjective Γ0 pr0 e0 ep0)
  let hreg0 : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω)≤ω by simp)
  letI := hreg0
  obtain ⟨hB0,hEval0,hTor0,hZero0,hInner0,hRaw0,hregHat,hComp0,hHol0⟩ :=
    LocalMaximalityCurveGaussian.gaussian_transport (g0 := g0)
      mu hc cover rho hr hbase phi hsmall Γ0 Γh pr0 prh e0 eh ep0 eph sm0 smh hg0 hgh
  let GH := LocalMaximalityModelMetric.bundle (gC :=
    LocalMaximalityCurveMetric.bundle (g0 := g0) mu hc cover phi hsmall)
  let GU := LocalMaximalityCurveUnscaledMetric.unscaled (g0 := g0) mu hc cover hsmall
  obtain ⟨hT,hU,hOld⟩ := LocalMaximalityCurveConformalOutput.target_inner_transport (g0 := g0)
    mu hc cover rho hr hbase phi hsmall Γ0 Γh pr0 prh e0 eh ep0 eph sm0 smh hg0 hgh hh
  dsimp only
  refine ⟨hT,hU,?_⟩
  letI := GH
  letI := hT
  let curvH := ThinPartConnectionTransport.curvature Space
  let LapH := ThinPartSourceSmooth.laplacian Γh hh eh phi
  let V : (p : Space) → TangentSpace P p := ThinPartSourceSmooth.gradient Γh hh eh phi
  let q := fun p => Real.exp (2*phi p)
  let ell := mvfderiv P phi
  let G : (p : Space) → TangentSpace P p := fun p => q p • V p
  rcases hOld with ⟨hV,hG,hGP,hMetric,hTor,hLC,hEq,hEval,hTrace,hLap,hHess,hInner⟩
  refine ⟨hV,hG,hGP,?_⟩
  letI := GU
  letI := hU
  let covU := ThinPartConnectionTransport.connection Space
  let curvU := ThinPartConnectionTransport.curvature Space
  let corr := fun p => LocalMaximalityConformalCorrection.correction (ell p) (G p)
  let cov := LocalMaximalityConformalConnection.conformal ell G
  refine ⟨hMetric,hTor,hLC,hEq,hEval,hTrace,hLap,hHess,hInner,?_⟩
  intro hhol
  obtain ⟨hHatLC,hHatEq,hHatCurv,hGauss⟩ := hHol0 hhol
  have hPair (p : Space) (U W : TangentSpace P p) :
      GH.g.inner p U W=q p*GU.g.inner p U W :=
    LocalMaximalityCurveUnscaledMetric.target_pairing mu hc cover phi hsmall p U W
  have hNum (i : Bool) (k : Kind) (p : Space) (hp : p∈(chart i k).source) :
      let E0 := field (chart i k) 1
      let E1 := field (chart i k) Complex.I
      let D := GU.g.inner p (E0 p) (E0 p)*GU.g.inner p (E1 p) (E1 p)-
        (GU.g.inner p (E0 p) (E1 p))^2
      GH.g.inner p (curvH E0 E1 E1 p) (E0 p)=
        q p*GU.g.inner p (curvU E0 E1 E1 p) (E0 p)-
        q p*D*LinearMap.trace ℝ (TangentSpace P p) (covU G p).toLinearMap := by
    dsimp only
    let c := chart i k
    let E0 := field c 1
    let E1 := field c Complex.I
    have h0 := (field_regular c (chart_mem i k) 1 p hp).mdifferentiableAt (by simp)
    have h1 := (field_regular c (chart_mem i k) Complex.I p hp).mdifferentiableAt (by simp)
    have hNear : ∀ᶠ r in 𝓝 p,MDifferentiableAt P (P).tangent
        (fun z => (⟨z,E1 z⟩ : TangentBundle P Space)) r := by
      filter_upwards [c.open_source.mem_nhds hp] with r hr
      exact (field_regular c (chart_mem i k) Complex.I r hr).mdifferentiableAt (by simp)
    have hWY := (hInner hhol i k (fun _ => Complex.I) contDiffOn_const p hp E1 h1).1
    have hWX := (hInner hhol i k (fun _ => Complex.I) contDiffOn_const p hp E0 h0).1
    have hGp := hG.mdifferentiable (by simp) p
    have hCY := LocalMaximalityConformalOutput.constructed_inner_regular ell G hGP E1 E1 p hGp h1 h1 hWY
    have hCX := LocalMaximalityConformalOutput.constructed_inner_regular ell G hGP E0 E1 p hGp h0 h1 hWX
    let b : Module.Basis (Fin 2) ℝ (TangentSpace P p) :=
      Complex.basisOneI.map (chartEquiv c (chart_mem i k) p hp).symm.toLinearEquiv
    have hb0 : b 0=E0 p := by
      simpa [b,Module.Basis.map_apply,Complex.coe_basisOneI] using
        (field_eq c (chart_mem i k) 1 p hp).symm
    have hb1 : b 1=E1 p := by
      simpa [b,Module.Basis.map_apply,Complex.coe_basisOneI] using
        (field_eq c (chart_mem i k) Complex.I p hp).symm
    have hs := hHess i k p hp 1 Complex.I
    have hraw := LocalMaximalityConformalCurvature.numerator_difference ell G hGP E0 E1 p
      hGp h0 h1 hWY hWX b hb0 hb1 hs
    have hInstalled : curvH E0 E1 E1 p=
        cov (fun r => cov E1 r (E1 r)) p (E0 p)-
        cov (fun r => cov E1 r (E0 r)) p (E1 p)-
        cov E1 p (VectorField.mlieBracket P E0 E1 p) := by
      letI := GH
      letI := hT
      exact LocalMaximalityGaugeCurvature.installed_curvature cov hLC E0 E1 E1 p hNear hCY hCX
    rw [hPair,hInstalled,hraw]
    ring
  refine ⟨hNum,?_⟩
  intro p
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover p
  let c := chart i k
  let E0 := field c 1
  let E1 := field c Complex.I
  let d := 1-‖BeltramiEnergy.selected cover mu p‖^2
  let D := GU.g.inner p (E0 p) (E0 p)*GU.g.inner p (E1 p) (E1 p)-
    (GU.g.inner p (E0 p) (E1 p))^2
  let NU := GU.g.inner p (curvU E0 E1 E1 p) (E0 p)
  let NH := GH.g.inner p (curvH E0 E1 E1 p) (E0 p)
  have hGa := hGauss i k p hp
  change 0<D ∧ D=(LocalMaximalityCurveRho.coordinate (g0 := g0) i k (c p))^2*d^2 ∧
    NU= -(LocalMaximalityCurveRho.coordinate (g0 := g0) i k (c p))^2*d ∧ NU/D= -1/d at hGa
  obtain ⟨hD,hDformula,hNUformula,hQuot⟩ := hGa
  have hNU : NU=(-1/d)*D := (div_eq_iff hD.ne').mp hQuot
  have hLaw := hNum i k p hp
  change NH=q p*NU-q p*D*LinearMap.trace ℝ (TangentSpace P p) (covU G p).toLinearMap at hLaw
  have hTargetCurv : curvH E0 E1 E1 p=
      GH.g.inner p (E0 p) (E1 p) • E1 p-GH.g.inner p (E1 p) (E1 p) • E0 p := by
    letI := GH
    letI := hT
    have h0 := (field_regular c (chart_mem i k) 1 p hp).mdifferentiableAt (by simp)
    have h1 := (field_regular c (chart_mem i k) Complex.I p hp).mdifferentiableAt (by simp)
    have h12 := (field_regular c (chart_mem i k) Complex.I p hp).of_le (show (2 : ℕ∞ω)≤∞ by simp)
    obtain ⟨z,hz⟩ := LocalMaximalityCurveDensityTransport.sourceCover_surjective Γh prh eh eph p
    obtain ⟨t,ht⟩ := (ThinPartFermi.homeomorph 1 one_ne_zero).surjective z
    change lift 1 t=z at ht
    have H := ThinPartCurvatureThird.source_all_fields prh smh
      (LocalMaximalityCurveDensityRegularity.cover_isometry
        (LocalMaximalityCurveMetric.bundle (g0 := g0) mu hc cover phi hsmall) prh smh hgh)
      t E0 E1 E1
    rw [ht,hz] at H
    exact H h0 h1 h12
  have hTargetN : NH= -(q p)^2*D := by
    letI := GH
    letI := hT
    have hi (U W : TangentSpace P p) : GH.g.inner p U W=inner ℝ U W := by rfl
    have hv := congrArg (fun U : TangentSpace P p => inner ℝ U (E0 p)) hTargetCurv
    simp only [inner_sub_left,real_inner_smul_left] at hv
    simp only [← hi] at hv
    have hs : GH.g.inner p (E1 p) (E0 p)=GH.g.inner p (E0 p) (E1 p) := by
      simpa only [hi] using (real_inner_comm (E1 p) (E0 p)).symm
    calc
      NH=GH.g.inner p (E0 p) (E1 p)*GH.g.inner p (E1 p) (E0 p)-
          GH.g.inner p (E1 p) (E1 p)*GH.g.inner p (E0 p) (E0 p) := hv
      _= -(q p)^2*D := by rw [hs,hPair,hPair,hPair];dsimp only [D];ring
  have hL := hLap p
  change LinearMap.trace ℝ (TangentSpace P p) (covU G p).toLinearMap=
    -q p*LapH p at hL
  rw [hNU,hL,hTargetN] at hLaw
  have hq : 0<q p := Real.exp_pos _
  have hd : 0<d := InverseMetric.denominator_pos _ (hsmall p)
  have he : (q p*D)*(q p*LapH p-(1/d-q p))=0 := by
    linear_combination -hLaw
  have he2 := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero hq.ne' hD.ne'))
  have he3 := congrArg (fun t : ℝ => t*d) he2
  field_simp [hd.ne'] at he3
  change LapH p=1/(q p*d)-1
  field_simp [hq.ne',hd.ne']
  nlinarith [he3]

end Bolza.LocalMaximalityCurveConformalCurvature
run_cmd do
  let i ← Lean.getConstInfo ``Bolza.LocalMaximalityCurveConformalCurvature.curvature_transport
  if i.type.hasSorry then Lean.throwError "recovery in type"
  if let some e := i.value? then
    if e.hasSorry then Lean.throwError "recovery in body"
