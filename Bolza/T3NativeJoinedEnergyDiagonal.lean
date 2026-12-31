/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.T3NativeFullEnergy
public import Bolza.T3NativeDeformedMetric
public import Bolza.LocalMaximalityCurveTwoRegion
public import Bolza.T3NativeTwoRegionDeepPrint
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option diagnostics true
set_option Elab.async false
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency true
namespace Bolza.T3NativeJoinedEnergyDiagonal
attribute [local irreducible] LocalMaximalityCurveMetric.bundle
open Topology Set Filter MeasureTheory Bundle Complex
open scoped Manifold ContDiff UpperHalfPlane ENNReal InnerProductSpace ComplexConjugate
open GluedCurve CurveAtlas ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
open LocalMaximalityCurveDensityTransport LocalMaximalityCurveTwoRegion
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
variable (G : WPNativeBolzaEvaluation.Geometry) (x y : Fin 3 → ℝ)
local notation "mu" => T3QuadraticDictionary.mu G (T3NativeWPUnits.normalizedDirection G x y)
local notation "hc" => T3QuadraticDictionary.mu_compatible G (T3NativeWPUnits.normalizedDirection G x y)
local notation "cover" => MeasurableFrame.canonicalCover
local notation "rho" => G.rho
local notation "hr" => G.compatible
local notation "hbase" => G.assembled
local notation "pr0" => G.projection
local notation "sm0" => G.localDiffeo
local notation "hg0" => G.pullback
local notation "Γ0" => G.group
local notation "h0" => G.disjoint
local notation "e0" => G.quotient
local notation "ep0" => G.projection_eq
variable (phi : Space → ℝ)
  (hmuPointwise : ∀ p,‖T3NativeFullEnergy.nativeMu G x y p‖<1)
local notation "gH" => T3NativeDeformedMetric.metric G x y phi hmuPointwise
variable (prh : ℍ → Space)
  (smh : letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    IsLocalDiffeomorph C P ω prh)
  (hgh : ∀ (z : ℍ) (v w : TangentSpace C z),(T3NativeDeformedMetric.metric G x y phi hmuPointwise).g.inner (prh z)
    (mfderiv C C prh z v) (mfderiv C C prh z w)=
      upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z w))
  (Γh : Subgroup (ℍ ≃ᵢ ℍ)) (hh : LocalDisjoint Γh) (eh : Ambient Γh ≃ₜ Space)
  (eph : ∀ z,eh (ambientProjection Γh z)=prh z)
local notation "μ0" => sourceVolume G.metric G.group G.disjoint G.quotient
local notation "μH" => sourceVolume gH Γh hh eh
local notation "ds" => T3NativeFullEnergy.nativeMu G x y
include hmuPointwise smh hgh eph

/-- Retain ONE existing two-region F and its WHOLE conclusion; append actual
native nonlinear energy, exact Q1/Q2/Q3/Q4 and a derived quartic graph bound.
Native measurability,k,pointwise smallness and physical cover data remain explicit. -/
theorem transport
    (hhol : ∀ (i : Bool) (k : Kind),DifferentiableOn ℂ
      (fun z => (LocalMaximalityCurveRho.coordinate (g0 := G.metric) i k z : ℂ)*
        conj (LocalMaximalityCurveMu.chartValue mu i k z)) (chart i k).target)
    (A0 : ThinPartAmbientL2.Cover Γ0 h0) (Ah : ThinPartAmbientL2.Cover Γh hh)
    (k : ℝ) (hk : 0≤k) (hk1 : k<1)
    (cs : ℝ) (hcs : 0<cs)
    (hmu : AEStronglyMeasurable (ds) μ0)
    (hm : ∀ᵐ p ∂μ0,‖ds p‖≤k)
    (hcs_eq : cs=ConformalComparison.secant (-Real.log (1-k^2)/2)) :
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  let G0 := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let GH := LocalMaximalityModelMetric.bundle (gC := gH)
  let hG0 := LocalMaximalityCurveDensityRegularity.cover_isometry G.metric pr0 sm0 hg0
  let hGH : letI := GH
      ∀ (z : ℍ) (v w : TangentSpace C z),
        inner ℝ (mfderiv C P prh z v) (mfderiv C P prh z w)=
          upperMetric z (ThinPartFermiCovering.realTangent z v)
            (ThinPartFermiCovering.realTangent z w) := by
    exact T3NativeDeformedMetric.cover_isometry G x y phi hmuPointwise prh smh hgh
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
  let Kraw := fun (u v : H0) p => FrameChange.assembledMetric cover rho p
    (InverseMetric.actual mu cover p (LocalMaximalityModelMetric.tangentEquiv p (V u p)))
    (LocalMaximalityModelMetric.tangentEquiv p (V v p))
  ∃ D : H0 →ₗ[ℝ] (Space → ℂ),∃ hD : ∀ u,MemLp (D u) 2 μ0,
    (∀ u,D u =ᵐ[μ0] LocalMaximalityCurveH1Coefficient.raw cover rho (V u)) ∧
    (∀ u,GradientForm.energy μ0 (D u)=D0 u u) ∧
    (∀ u v,NonlinearForm.integralForm μ0 D hD u v=D0 u v) ∧
    (∀ u,GradientForm.energy μ0 (D u)≤‖u‖^2) ∧
    (∀ u v,|NonlinearForm.integralForm μ0 D hD u v|≤‖u‖*‖v‖) ∧
    (∀ (f : Space → ℝ) (hf : ContMDiff C 𝓘(ℝ,ℝ) ∞ f),
      D (T3AxialBaseline.liftSmooth G A0 f hf) =ᵐ[μ0]
        LocalMaximalityCurveH1Coefficient.raw cover rho
          (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient f)) ∧
    (∀ (a : Fin 3 → ℝ) (i : Fin 3),D (T3JointNativeForms.nativeCorrector G A0 a i) =ᵐ[μ0]
      LocalMaximalityCurveH1Coefficient.raw cover rho
        (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient
          (T3JointNativeForms.nativeCorrectorValue G a i))) ∧
  ∃ (F : H0 ≃L[ℝ] Hh) (Q : CoerciveForm H0) (f : Lp ℝ 2 μ0)
    (W W2 : H0 →L[ℝ] H0 →L[ℝ] ℝ),
    (
    (∀ u,(F u).val =ᵐ[μH] u.val ∧ (F u).val =ᵐ[μ0] u.val) ∧
    F one0 = oneH ∧
    Q.c = min ((1-k)/(1+k)) (cs*(1-k^2)) ∧
    (∀ u v,Integrable (Kraw u v) μ0 ∧ Dh (F u) (F v)=∫ p,Kraw u v p ∂μ0) ∧
    (∀ u v,Integrable (fun p => (cs*KernelForm.weight (BeltramiEnergy.selected cover mu) p)*u.val p*v.val p) μ0 ∧
      Q.form u v=Dh (F u) (F v)+
        ∫ p,(cs*KernelForm.weight (BeltramiEnergy.selected cover mu) p)*u.val p*v.val p ∂μ0) ∧
    (∀ᵐ p ∂μ0,f p=‖BeltramiEnergy.selected cover mu p‖^2) ∧
    (∀ v : H0,Integrable (fun p => ‖BeltramiEnergy.selected cover mu p‖^2*v.val p) μ0 ∧
      Q.form (Q.solve (lf f)) v=∫ p,‖BeltramiEnergy.selected cover mu p‖^2*v.val p ∂μ0) ∧
    (∀ᵐ p ∂μ0,0≤(Q.solve (lf f)).val p ∧ (Q.solve (lf f)).val p≤phi p) ∧
    (∀ u v,Integrable (fun p => KernelForm.weight (BeltramiEnergy.selected cover mu) p*u.val p*v.val p) μ0 ∧
      W u v=∫ p,KernelForm.weight (BeltramiEnergy.selected cover mu) p*u.val p*v.val p ∂μ0) ∧
    (∀ u v,Integrable (fun p => KernelForm.weight (BeltramiEnergy.selected cover mu) p*
        (1+2*(Q.solve (lf f)).val p)*u.val p*v.val p) μ0 ∧
      W2 u v=∫ p,KernelForm.weight (BeltramiEnergy.selected cover mu) p*
        (1+2*(Q.solve (lf f)).val p)*u.val p*v.val p ∂μ0) ∧
    (∀ u v,W u v=W v u) ∧ (∀ u v,W2 u v=W2 v u) ∧
    (∀ u,W u u≤W2 u u ∧ W2 u u≤Mh (F u) (F u)) ∧
    0<W one0 one0 ∧ 0<W2 one0 one0 ∧
    ∀ {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
      (b : OrthonormalBasis (Fin 3) ℝ U) (cone base corrector : Fin 3 → H0),
    let Tc := tripleMap b cone
    let Tk := correctedMap b base corrector
    let K := Dh.compl₁₂ F.toLinearMap F.toLinearMap
    ∀ (L H₂ H₃ H₄ : H0 →ₗ[ℝ] H0 →ₗ[ℝ] ℝ) (Λ : ℝ) (hΛ : 0<Λ)
      {t X Y η κ a m n₀ d α β γ e₂ e₃ C4 R : ℝ},
      0<t → t≤R → 0≤X → 0≤Y → X^2+Y^2=1 → 0≤η → 0<κ →
      κ^2*(1+η^2)≤η^2 → 0≤a → 0≤n₀ → 0<d →
      d*(1+η^2)≤m-n₀*η^2 → 0≤α → 0≤β → 0≤γ → 0≤e₃ → 0≤C4 →
      α*R+β*R^2+γ*R^3<a*κ → e₂+e₃*R+C4*R^2<d →
      ∀ (hL : ∀ u v,L u v=L v u),
      (∃ i,(TestForms.matrix_isHermitian b Tc L hL).eigenvalues i≤-(a*Y*t)) →
      (K-Λ • SchurMass.form W.toLinearMap₁₂ one0).compl₁₂ Tc Tc=
        (L+H₂+H₃+H₄).compl₁₂ Tc Tc →
      (∀ u,‖u‖=1 → H₂ (Tc u) (Tc u)≤α*t^2) →
      (∀ u,‖u‖=1 → H₃ (Tc u) (Tc u)≤β*t^3) →
      (∀ u,‖u‖=1 → H₄ (Tc u) (Tc u)≤γ*t^4) →
      (Y<η*X → (TestForms.matrix b Tk K-
        Λ • TestForms.matrix b Tk (SchurMass.form W2.toLinearMap₁₂ one0)).trace≤
        (-m*X^2+n₀*Y^2+e₂)*t^2+e₃*t^3+C4*t^4) → lambdaH<Λ    ) ∧
    (∀ u v,Dh (F u) (F v)=NonlinearForm.integralForm μ0
      (NonlinearForm.deformedGradient D ds)
      (NonlinearForm.deformed_memLp D hD ds k hk hk1 hmu hm) u v) ∧
    (∀ u v,Dh (F u) (F v)=D0 u v+
      GradientForm.l2Form μ0 D hD ds k hmu hm u v+
      HigherEnergy.quadratic μ0 D hD ds k hk hmu hm u v+
      HigherEnergy.cubic μ0 D hD ds k hk hmu hm u v+
      HigherEnergy.quartic μ0 D hD ds k hk hk1 hmu hm u v) ∧
    (∀ u v,|HigherEnergy.quartic μ0 D hD ds k hk hk1 hmu hm u v|≤
      (2*k^4/(1-k))*‖u‖*‖v‖) ∧
    (∀ u,0≤HigherEnergy.quartic μ0 D hD ds k hk hk1 hmu hm u u ∧
      HigherEnergy.quartic μ0 D hD ds k hk hk1 hmu hm u u≤
        (2*k^4/(1-k))*D0 u u) := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  let G0 := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let GH := LocalMaximalityModelMetric.bundle (gC := gH)
  let hG0 := LocalMaximalityCurveDensityRegularity.cover_isometry G.metric pr0 sm0 hg0
  let hGH : letI := GH
      ∀ (z : ℍ) (v w : TangentSpace C z),
        inner ℝ (mfderiv C P prh z v) (mfderiv C P prh z w)=
          upperMetric z (ThinPartFermiCovering.realTangent z v)
            (ThinPartFermiCovering.realTangent z w) := by
    exact T3NativeDeformedMetric.cover_isometry G x y phi hmuPointwise prh smh hgh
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
  let Kraw := fun (u v : H0) p => FrameChange.assembledMetric cover rho p
    (InverseMetric.actual mu cover p (LocalMaximalityModelMetric.tangentEquiv p (V u p)))
    (LocalMaximalityModelMetric.tangentEquiv p (V v p))
  letI := G.metric
  letI := T3NativeH1Coefficient.metric_continuous G
  obtain ⟨D,hD,hAE,he,hbaseD,hbound,hpair,hSmooth,hCorrector⟩ :=
    T3NativeFullEnergy.admission G A0
  have he0 (u : H0) : GradientForm.energy μ0 (D u)=D0 u u := he u
  have hbaseD0 (u v : H0) : NonlinearForm.integralForm μ0 D hD u v=D0 u v :=
    hbaseD u v
  obtain ⟨F,Q,f,W,W2,hrest⟩ := T3NativeTwoRegionDeepPrint.transport
    (G:=G) (x:=x) (y:=y) (phi:=phi) (hmuPointwise:=hmuPointwise)
    (prh:=prh) (smh:=smh) (hgh:=hgh) (Γh:=Γh) (hh:=hh) (eh:=eh) (eph:=eph)
    hhol A0 Ah k hk hk1 cs hcs hmu hm hcs_eq
  have hK := hrest.2.2.2.1
  let nl := NonlinearForm.integralForm μ0 (NonlinearForm.deformedGradient D ds)
    (NonlinearForm.deformed_memLp D hD ds k hk hk1 hmu hm)
  have hdiag (u : H0) : Dh (F u) (F u)=nl u u := by
    have hDensity : (∫ p,Kraw u u p ∂μ0)=NonlinearEnergy.energy μ0 ds (D u) := by
      unfold NonlinearEnergy.energy
      apply integral_congr_ae
      filter_upwards [hAE u] with p hp
      have hc0 : NonlinearEnergy.density (ds p)
          (LocalMaximalityCurveH1Coefficient.raw cover rho (V u) p)=Kraw u u p := by
        exact (LocalMaximalityCurveCoefficient.coefficient_nonlinear cover rho hr hbase mu hc
          (fun q => LocalMaximalityModelMetric.tangentEquiv q (V u q)) p).trans (hbase p _ _)
      exact ((congrArg (NonlinearEnergy.density (ds p)) hp).trans hc0).symm
    have hNlEnergy : nl u u=NonlinearEnergy.energy μ0 ds (D u) :=
      (NonlinearForm.integralForm_diag μ0 (NonlinearForm.deformedGradient D ds)
        (NonlinearForm.deformed_memLp D hD ds k hk hk1 hmu hm) u).trans
          (NonlinearForm.deformed_energy D ds k hk1 hm u)
    exact ((hK u u).2.trans hDensity).trans hNlEnergy.symm
  have hsymD (u v : H0) : Dh (F u) (F v)=Dh (F v) (F u) :=
    LocalMaximalitySourceRayleigh.energy_symmetric Γh hh prh eh eph smh hGH Ah _ _
  have hnl (u v : H0) : Dh (F u) (F v)=nl u v := by
    have hx := hdiag (u+v)
    simp only [map_add,LinearMap.add_apply] at hx
    have hsymNl : nl v u=nl u v :=
      NonlinearForm.integralForm_symm μ0 (NonlinearForm.deformedGradient D ds) _ v u
    rw [hsymD v u,hsymNl] at hx
    have hu := hdiag u
    have hv := hdiag v
    linarith
  refine ⟨D,hD,hAE,he,hbaseD,hbound,hpair,hSmooth,hCorrector,
    F,Q,f,W,W2,hrest,hnl,?_,?_,?_⟩
  · intro u v
    rw [hnl]
    have hd := congrArg (fun b : H0 →ₗ[ℝ] H0 →ₗ[ℝ] ℝ => b u v)
      (HigherEnergy.form_decomposition μ0 D hD ds k hk hk1 hmu hm)
    change nl u v=NonlinearForm.integralForm μ0 D hD u v+
      GradientForm.l2Form μ0 D hD ds k hmu hm u v+
      HigherEnergy.quadratic μ0 D hD ds k hk hmu hm u v+
      HigherEnergy.cubic μ0 D hD ds k hk hmu hm u v+
      HigherEnergy.quartic μ0 D hD ds k hk hk1 hmu hm u v at hd
    rw [hbaseD0 u v] at hd
    exact hd
  · intro u v
    exact (LocalMaximalityHigherGraphBounds.bounds μ0 D hD ds k hk hk1 hmu hm hbound u v).2.2.2
  · intro u
    refine ⟨HigherEnergy.quartic_nonneg μ0 D hD ds k hk hk1 hmu hm u,?_⟩
    have hq := HigherEnergy.quartic_bound μ0 D hD ds k hk hk1 hmu hm u
    rw [he0 u] at hq
    exact hq

end Bolza.T3NativeJoinedEnergyDiagonal
run_cmd do
  let info ← Lean.getConstInfo ``Bolza.T3NativeJoinedEnergyDiagonal.transport
  if info.type.hasSorry then Lean.throwError "transport: recovery in TYPE"
  if let some value := info.value? then
    if value.hasSorry then Lean.throwError "transport: recovery in VALUE"
set_option pp.deepTerms true
set_option pp.maxSteps 100000
set_option pp.proofs true in
#print Bolza.T3NativeJoinedEnergyDiagonal.transport
#print axioms Bolza.T3NativeJoinedEnergyDiagonal.transport
