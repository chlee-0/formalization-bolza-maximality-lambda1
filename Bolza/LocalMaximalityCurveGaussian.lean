/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityCurveCurvature
public import Bolza.LocalMaximalityGaussianFrame
public import Bolza.ThinPartCurvatureThird
public import Bolza.LocalMaximalityCurveGaugeOutput
public import Bolza.LocalMaximalityCurveUnscaledMetric
public import Bolza.LocalMaximalityGaugeMetric
public import Bolza.LocalMaximalityGaugeCurvature
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurveGaussian
open Topology Set Filter Bundle Complex
open scoped Manifold ContDiff UpperHalfPlane ComplexConjugate
open GluedCurve CurveAtlas ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
open LocalMaximalityChartFields LocalMaximalityCurveTensorAction
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
local notation "T" => LocalMaximalityModelMetric.tangentEquiv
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
include phi hc hr hbase hsmall ep0 eph sm0 smh hg0 hgh in
/-- Retain ONE old gauge and its qualified curvature laws, then derive the actual
Gaussian numerator, positive Gram determinant and quotient from baseline hyperbolic
curvature and literal distortion actions. Holomorphicity stays explicit. -/
theorem gaussian_transport :
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := g0)
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr0 sm0
    (LocalMaximalityCurveDensityRegularity.cover_isometry g0 pr0 sm0 hg0)
    (LocalMaximalityCurveDensityTransport.sourceCover_surjective Γ0 pr0 e0 ep0)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω)≤ω by simp)
  let B := realTensor mu hc cover
  let A := realDistortion mu hc cover hsmall
  let curv0 := ThinPartConnectionTransport.curvature Space
  ∃ hB : ∀ (p : Space) (Y : (q : Space) → TangentSpace P q),
      MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P Space)) p →
      MDifferentiableAt P (P).tangent (fun q => (⟨q,B q (Y q)⟩ : TangentBundle P Space)) p,
    let cov := LocalMaximalityGaugeConnection.gauge B A hB
    (∀ (Y : (q : Space) → TangentSpace P q) (p : Space),
      MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P Space)) p →
      cov Y p=(A p).symm.toContinuousLinearMap.comp
        (ThinPartConnectionTransport.connection Space (fun q => A q (Y q)) p)) ∧
    (∀ (X Y : (q : Space) → TangentSpace P q) (p : Space),
      MDifferentiableAt P (P).tangent (fun q => (⟨q,X q⟩ : TangentBundle P Space)) p →
      MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P Space)) p →
      cov.torsion p (X p) (Y p)=
        (A p).symm (((LocalMaximalityTensorDerivative.fiber B p (hB p)).flip-
          LocalMaximalityTensorDerivative.fiber B p (hB p)) (X p) (Y p))) ∧
    (∀ (hhol : ∀ (i : Bool) (k : Kind), DifferentiableOn ℂ
      (fun z => (LocalMaximalityCurveRho.coordinate (g0 := g0) i k z : ℂ)*
        conj (LocalMaximalityCurveMu.chartValue mu i k z)) (chart i k).target),
      cov.torsion=0) ∧
    (∀ (i : Bool) (k : Kind) (f : ℂ → ℂ),ContDiffOn ℝ ∞ f (chart i k).target →
      ∀ p∈(chart i k).source,∀ (Y : (q : Space) → TangentSpace P q),
        MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P Space)) p →
        MDifferentiableAt P (P).tangent (fun q => (⟨q,
          ThinPartConnectionTransport.connection Space
            (fun r => A r (field (chart i k) (f ((chart i k) r)) r)) q (Y q)⟩ : TangentBundle P Space)) p ∧
        MDifferentiableAt P (P).tangent (fun q => (⟨q,
          cov (fun r => field (chart i k) (f ((chart i k) r)) r) q (Y q)⟩ : TangentBundle P Space)) p) ∧
    (∀ (i : Bool) (k : Kind) (f : ℂ → ℂ),ContDiffOn ℝ ∞ f (chart i k).target →
      ∀ p∈(chart i k).source,∀ (X Y : (q : Space) → TangentSpace P q),
        MDifferentiableAt P (P).tangent (fun q => (⟨q,X q⟩ : TangentBundle P Space)) p →
        MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P Space)) p →
        let Z := fun r => field (chart i k) (f ((chart i k) r)) r
        cov (fun q => cov Z q (Y q)) p (X p)-cov (fun q => cov Z q (X q)) p (Y p)-
          cov Z p (VectorField.mlieBracket P X Y p)=
            (A p).symm (curv0 X Y (fun q => A q (Z q)) p)) ∧
    ∃ hreg : letI := LocalMaximalityCurveUnscaledMetric.unscaled (g0 := g0) mu hc cover hsmall
        IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p),
      letI := LocalMaximalityCurveUnscaledMetric.unscaled (g0 := g0) mu hc cover hsmall
      letI := hreg
      cov.IsMetricCompatible ∧
      ∀ (hhol : ∀ (i : Bool) (k : Kind), DifferentiableOn ℂ
        (fun z => (LocalMaximalityCurveRho.coordinate (g0 := g0) i k z : ℂ)*
          conj (LocalMaximalityCurveMu.chartValue mu i k z)) (chart i k).target),
        cov.IsLeviCivitaConnection ∧
        (∀ (U : (q : Space) → TangentSpace P q) (p : Space),
          MDifferentiableAt P (P).tangent (fun q => (⟨q,U q⟩ : TangentBundle P Space)) p →
          cov U p=ThinPartConnectionTransport.connection Space U p) ∧
        (∀ (i : Bool) (k : Kind) (f : ℂ → ℂ),ContDiffOn ℝ ∞ f (chart i k).target →
          ∀ p∈(chart i k).source,∀ (X Y : (q : Space) → TangentSpace P q),
            MDifferentiableAt P (P).tangent (fun q => (⟨q,X q⟩ : TangentBundle P Space)) p →
            MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P Space)) p →
            let Z := fun r => field (chart i k) (f ((chart i k) r)) r
            ThinPartConnectionTransport.curvature Space X Y Z p=
              (A p).symm (curv0 X Y (fun q => A q (Z q)) p)) ∧
        ∀ (i : Bool) (k : Kind) (p : Space),p∈(chart i k).source →
          let c := chart i k
          let E0 := field c 1
          let E1 := field c Complex.I
          let R := LocalMaximalityCurveRho.coordinate (g0 := g0) i k (c p)
          let d := 1-‖BeltramiEnergy.selected cover mu p‖^2
          let D := inner ℝ (E0 p) (E0 p)*inner ℝ (E1 p) (E1 p)-(inner ℝ (E0 p) (E1 p))^2
          let N := inner ℝ (ThinPartConnectionTransport.curvature Space E0 E1 E1 p) (E0 p)
          0<D ∧ D=R^2*d^2 ∧ N= -R^2*d ∧ N/D= -1/d := by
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
  let B := realTensor mu hc cover
  let A := realDistortion mu hc cover hsmall
  let curv0 := ThinPartConnectionTransport.curvature Space
  have hBase (p : Space) (X Y Z : (q : Space) → TangentSpace P q)
      (hX : MDifferentiableAt P (P).tangent (fun q => (⟨q,X q⟩ : TangentBundle P Space)) p)
      (hY : MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P Space)) p)
      (hZ : ContMDiffAt P (P).tangent 2 (fun q => (⟨q,Z q⟩ : TangentBundle P Space)) p) :
      curv0 X Y Z p=gR0.g.inner p (X p) (Z p) • Y p-gR0.g.inner p (Y p) (Z p) • X p := by
    obtain ⟨z,rfl⟩ := LocalMaximalityCurveDensityTransport.sourceCover_surjective Γ0 pr0 e0 ep0 p
    obtain ⟨t,ht⟩ := (ThinPartFermi.homeomorph 1 one_ne_zero).surjective z
    change lift 1 t=z at ht
    subst z
    exact ThinPartCurvatureThird.source_all_fields pr0 sm0
      (LocalMaximalityCurveDensityRegularity.cover_isometry g0 pr0 sm0 hg0) t X Y Z hX hY hZ
  obtain ⟨hB,hEval,hTor,hZero,hInner,hRaw,hreg,hComp,hLC⟩ :=
    LocalMaximalityCurveCurvature.curvature_transport (g0 := g0)
      mu hc cover rho hr hbase phi hsmall Γ0 Γh pr0 prh e0 eh ep0 eph sm0 smh hg0 hgh
  let cov := LocalMaximalityGaugeConnection.gauge B A hB
  let gh := LocalMaximalityCurveUnscaledMetric.unscaled (g0 := g0) mu hc cover hsmall
  dsimp only
  refine ⟨hB,hEval,hTor,hZero,hInner,hRaw,hreg,?_⟩
  letI := gh
  letI := hreg
  refine ⟨hComp,?_⟩
  intro hhol
  obtain ⟨hLC0,hEq,hCurv⟩ := hLC hhol
  refine ⟨hLC0,hEq,hCurv,?_⟩
  intro i k p hp
  let c := chart i k
  let E0 := field c 1
  let E1 := field c Complex.I
  let R := LocalMaximalityCurveRho.coordinate (g0 := g0) i k (c p)
  let d := 1-‖BeltramiEnergy.selected cover mu p‖^2
  let curvhat := ThinPartConnectionTransport.curvature Space
  let D := gh.g.inner p (E0 p) (E0 p)*gh.g.inner p (E1 p) (E1 p)-
    (gh.g.inner p (E0 p) (E1 p))^2
  let N := gh.g.inner p (curvhat E0 E1 E1 p) (E0 p)
  change 0<D ∧ D=R^2*d^2 ∧ N= -R^2*d ∧ N/D= -1/d
  obtain ⟨hR,hpos,hFields,hBracket,hPair,hConn,hUnit,hOutput⟩ :=
    LocalMaximalityCurveChartConnection.coordinate_connection (g0 := g0)
      cover rho hr hbase Γ0 pr0 e0 ep0 sm0 hg0 i k
  have he0 := (hFields p hp 1).mdifferentiableAt (by simp)
  have he1 := (hFields p hp Complex.I).mdifferentiableAt (by simp)
  have hAZ := (LocalMaximalityCurveTensorAction.smooth_transport (g0 := g0)
    mu hc cover rho hr hbase phi hsmall Γ0 Γh pr0 prh e0 eh ep0 eph sm0 smh hg0 hgh
      i k (fun _ => Complex.I) contDiffOn_const p hp).2
  have hBase0 := hBase p E0 E1 (fun q => A q (E1 q)) he0 he1
    (hAZ.of_le (show (2 : ℕ∞ω)≤∞ by simp))
  have hvec : curvhat E0 E1 E1 p=(A p).symm
      (gR0.g.inner p (E0 p) (A p (E1 p)) • E1 p-
        gR0.g.inner p (E1 p) (A p (E1 p)) • E0 p) := by
    exact (hCurv i k (fun _ => Complex.I) contDiffOn_const p hp E0 E1 he0 he1).trans
      (congrArg (A p).symm hBase0)
  letI := gR0
  have hBaseInner (u v : TangentSpace P p) : gR0.g.inner p u v=inner ℝ u v := rfl
  let m := mu i k ⟨p,hp⟩
  have h00 : inner ℝ (E0 p) (E0 p)=R := by simpa [Complex.inner] using hPair p hp 1 1
  have h01 : inner ℝ (E0 p) (E1 p)=0 := by simpa [Complex.inner] using hPair p hp 1 Complex.I
  have h11 : inner ℝ (E1 p) (E1 p)=R := by simpa [Complex.inner] using hPair p hp Complex.I Complex.I
  have hA := LocalMaximalityCurveTensorDifferentiable.distortion_add mu hc cover hsmall
  have hBunit := LocalMaximalityCurveTensorAction.tensor_units mu hc cover i k p hp
  have hA0 : A p (E0 p)=(1+m.re) • E0 p+m.im • E1 p := by
    rw [hA,hBunit.1]
    module
  have hA1 : A p (E1 p)=m.im • E0 p+(1-m.re) • E1 p := by
    rw [hA,hBunit.2]
    module
  have hd : d=1-(m.re^2+m.im^2) := by
    dsimp only [d,m]
    rw [BeltramiEnergy.selected_norm_in_chart cover mu hc i k p hp,← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply,pow_two]
  have hdpos : 0<d := InverseMetric.denominator_pos _ (hsmall p)
  have hRpos : 0<R := hpos (c p) (c.map_source hp)
  have hH (u v : TangentSpace P p) : gh.g.inner p u v=inner ℝ (A p u) (A p v) :=
    LocalMaximalityCurveUnscaledMetric.unscaled_pairing (g0 := g0) mu hc cover hsmall p u v
  have hD : D=R^2*d^2 := by
    dsimp only [D]
    simp only [hH]
    simpa only [ContinuousLinearEquiv.coe_toLinearEquiv,hd] using LocalMaximalityGaussianFrame.gram (A p).toLinearEquiv
      (E0 p) (E1 p) R m.re m.im h00 h01 h11 hA0 hA1
  have hN : N= -R^2*d := by
    dsimp only [N]
    rw [hH,hvec]
    simpa only [ContinuousLinearEquiv.coe_toLinearEquiv,ContinuousLinearEquiv.coe_symm_toLinearEquiv,
      hBaseInner,hd] using LocalMaximalityGaussianFrame.numerator (A p).toLinearEquiv
      (E0 p) (E1 p) R m.re m.im h00 h01 h11 hA0 hA1
  have hQ := LocalMaximalityGaussianFrame.quotient R d hRpos hdpos
  refine ⟨?_,hD,hN,?_⟩
  · rw [hD]
    exact hQ.1
  · rw [hN,hD]
    exact hQ.2
end Bolza.LocalMaximalityCurveGaussian
run_cmd do
  let n := ``Bolza.LocalMaximalityCurveGaussian.gaussian_transport
  let i ← Lean.getConstInfo n
  if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
  if let some e := i.value? then
    if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
