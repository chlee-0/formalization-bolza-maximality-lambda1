/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityCurvePhiMinorant
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurveTwoRegion

section Algebraic
variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup Z] [Module ℝ Z]

def pushForm (F : V ≃ₗ[ℝ] Z) (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    Z →ₗ[ℝ] Z →ₗ[ℝ] ℝ := M.compl₁₂ F.symm.toLinearMap F.symm.toLinearMap

theorem pushForm_apply (F : V ≃ₗ[ℝ] Z) (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v : Z) :
    pushForm F M u v = M (F.symm u) (F.symm v) := rfl

theorem pushForm_symm (F : V ≃ₗ[ℝ] Z) (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hM : ∀ u v, M u v = M v u) (u v : Z) :
    pushForm F M u v = pushForm F M v u := hM _ _

theorem pushForm_positive_total (F : V ≃ₗ[ℝ] Z) (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (one : V) (hT : 0 < M one one) : 0 < pushForm F M (F one) (F one) := by
  simpa only [pushForm_apply, F.symm_apply_apply] using hT

theorem pushForm_dominated (F : V ≃ₗ[ℝ] Z) (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (N : Z →ₗ[ℝ] Z →ₗ[ℝ] ℝ) (hMN : ∀ u, M u u ≤ N (F u) (F u)) (v : Z) :
    pushForm F M v v ≤ N v v := by
  simpa only [pushForm_apply, F.apply_symm_apply] using hMN (F.symm v)

/-- BOTH inputs and the complete Schur form are transported; no unit total mass. -/
theorem schur_push (F : V ≃ₗ[ℝ] Z) (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (one : V)
    (hM : ∀ u v, M u v = M v u) (hT : M one one ≠ 0) :
    (SchurMass.form (pushForm F M) (F one)).compl₁₂ F.toLinearMap F.toLinearMap =
      SchurMass.form M one := by
  have hT' : pushForm F M (F one) (F one) ≠ 0 := by
    simpa only [pushForm_apply, F.symm_apply_apply] using hT
  ext u v
  change SchurMass.form (pushForm F M) (F one) (F u) (F v) = SchurMass.form M one u v
  rw [SchurMass.form_apply _ _ (pushForm_symm F M hM) hT',
    SchurMass.form_apply M one hM hT]
  simp only [pushForm_apply, F.symm_apply_apply]

theorem schur_push_apply (F : V ≃ₗ[ℝ] Z) (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (one : V)
    (hM : ∀ u v, M u v = M v u) (hT : M one one ≠ 0) (u v : V) :
    SchurMass.form (pushForm F M) (F one) (F u) (F v) = SchurMass.form M one u v := by
  exact congrArg (fun B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ => B u v) (schur_push F M one hM hT)
end Algebraic

section Trials
variable {U V Z : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup Z] [Module ℝ Z]

def tripleMap (b : OrthonormalBasis (Fin 3) ℝ U) (triple : Fin 3 → V) : U →ₗ[ℝ] V :=
  b.toBasis.constr ℝ triple

theorem tripleMap_apply (b : OrthonormalBasis (Fin 3) ℝ U) (triple : Fin 3 → V) (u : U) :
    tripleMap b triple u = ∑ i, b.toBasis.equivFun u i • triple i := by
  exact b.toBasis.constr_apply_fintype ℝ triple u

theorem tripleMap_basis (b : OrthonormalBasis (Fin 3) ℝ U) (triple : Fin 3 → V) (i : Fin 3) :
    tripleMap b triple (b i) = triple i := by
  exact b.toBasis.constr_basis ℝ triple i

def correctedMap (b : OrthonormalBasis (Fin 3) ℝ U)
    (base corrector : Fin 3 → V) : U →ₗ[ℝ] V := tripleMap b (fun i => base i + corrector i)

theorem correctedMap_basis (b : OrthonormalBasis (Fin 3) ℝ U)
    (base corrector : Fin 3 → V) (i : Fin 3) :
    correctedMap b base corrector (b i) = base i + corrector i :=
  tripleMap_basis b (fun j => base j + corrector j) i

theorem matrix_push (F : V ≃ₗ[ℝ] Z) (b : OrthonormalBasis (Fin 3) ℝ U)
    (T : U →ₗ[ℝ] V) (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    TestForms.matrix b (F.toLinearMap.comp T) (pushForm F M) = TestForms.matrix b T M := by
  ext i j
  simp only [TestForms.matrix_apply, LinearMap.comp_apply, pushForm_apply, LinearEquiv.coe_coe, F.symm_apply_apply]
end Trials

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
  (phi : Space → ℝ) (hmuPointwise : ∀ p,‖BeltramiEnergy.selected cover mu p‖<1)
local notation "gH" => LocalMaximalityCurveMetric.bundle (g0 := g0) mu hc cover phi hmuPointwise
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
    (LocalMaximalityCurveMetric.bundle (g0 := g0) mu hc cover phi hmuPointwise).g.inner (prh z)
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
include hc hr hbase hmuPointwise sm0 smh hg0 hgh ep0 eph


set_option profiler true in
set_option trace.profiler true in
set_option trace.profiler.threshold 500 in
theorem two_region_transport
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
  let Kraw := fun (u v : H0) p => FrameChange.assembledMetric cover rho p
    (InverseMetric.actual mu cover p (LocalMaximalityModelMetric.tangentEquiv p (V u p)))
    (LocalMaximalityModelMetric.tangentEquiv p (V v p))
  ∃ (F : H0 ≃L[ℝ] Hh) (Q : CoerciveForm H0) (f : Lp ℝ 2 μ0)
    (W W2 : H0 →L[ℝ] H0 →L[ℝ] ℝ),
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
        (-m*X^2+n₀*Y^2+e₂)*t^2+e₃*t^3+C4*t^4) → lambdaH<Λ
 := by
  let _ := LocalMaximalityCurveModelVolume.baseMetric
  let _ := ThinPartRealModel.chartedSpace Space
  let _ : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  let G0 := LocalMaximalityModelMetric.bundle (gC := g0)
  let GH := LocalMaximalityModelMetric.bundle (gC := gH)
  let hG0 := LocalMaximalityCurveDensityRegularity.cover_isometry g0 pr0 sm0 hg0
  let hGH := LocalMaximalityCurveDensityRegularity.cover_isometry gH prh smh hgh
  let sp0 := sourceCover_surjective Γ0 pr0 e0 ep0
  let sph := sourceCover_surjective Γh prh eh eph
  let _ := G0
  let _ := ThinPartSourceMetricRegularity.source_analytic_bundle pr0 sm0 hG0 sp0
  let _ : IsContMDiffRiemannianBundle P 1 Plane (fun y : Space => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let H0 := ThinPartSourceH1.ScalarH1 Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let _ : NormedAddCommGroup H0 := ThinPartSourceH1.scalarNormedGroup Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let _ : NormedSpace ℝ H0 := ThinPartSourceH1.scalarNormedSpace Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let _ : InnerProductSpace ℝ H0 := ThinPartSourceH1.scalarInnerProduct Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let _ : CompleteSpace H0 := ThinPartSourceH1.scalar_complete Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let F0 := LocalMaximalitySourceShifted.reference Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let D0 := LocalMaximalitySourceRayleigh.energyForm Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let M0 := LocalMaximalitySourceRayleigh.massForm Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let one0 := LocalMaximalitySourceRayleigh.one Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let lf := LocalMaximalitySourceShifted.load Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let V := fun (u : H0) p => ThinPartSourceH1.gradient Γ0 h0 pr0 e0 ep0 sm0 hG0 A0 u p
  let base_value_bound := LocalMaximalitySourceShifted.value_bound Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let base_mass_diag := LocalMaximalitySourceRayleigh.mass_diag Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let base_load_apply := LocalMaximalitySourceShifted.load_apply Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let _ := GH
  let _ := ThinPartSourceMetricRegularity.source_analytic_bundle prh smh hGH sph
  let _ : IsContMDiffRiemannianBundle P 1 Plane (fun y : Space => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let Hh := ThinPartSourceH1.ScalarH1 Γh hh prh eh eph smh hGH Ah
  let _ : NormedAddCommGroup Hh := ThinPartSourceH1.scalarNormedGroup Γh hh prh eh eph smh hGH Ah
  let _ : NormedSpace ℝ Hh := ThinPartSourceH1.scalarNormedSpace Γh hh prh eh eph smh hGH Ah
  let Dh := LocalMaximalitySourceRayleigh.energyForm Γh hh prh eh eph smh hGH Ah
  let Mh := LocalMaximalitySourceRayleigh.massForm Γh hh prh eh eph smh hGH Ah
  let oneH := LocalMaximalitySourceRayleigh.one Γh hh prh eh eph smh hGH Ah
  let lambdaH := ThinPartIntrinsicSpectrum.lambda1 (M := Space)
  let Kraw := fun (u v : H0) p => FrameChange.assembledMetric cover rho p
    (InverseMetric.actual mu cover p (LocalMaximalityModelMetric.tangentEquiv p (V u p)))
    (LocalMaximalityModelMetric.tangentEquiv p (V v p))
  have hTransport :=
    LocalMaximalityCurvePhiMinorant.minorant_transport (g0 := g0)
      mu hc cover rho hr hbase phi hmuPointwise pr0 prh sm0 smh hg0 hgh
      Γ0 Γh h0 hh e0 eh ep0 eph hhol A0 Ah k hk hk1 cs hcs hmu hm hcs_eq
  -- Open the dependent witnesses and project only the fields used below.
  obtain ⟨D, hD, hGradient⟩ := hTransport.2
  obtain ⟨values, hv, hValues⟩ := hGradient.2.2.2
  obtain ⟨F, Q, hForms⟩ := hValues.2
  have hval := hForms.1
  have hK := hForms.2.1
  have hw := hForms.2.2.1
  have hQc := hForms.2.2.2.1
  obtain ⟨p0, t0, hConformal⟩ := hForms.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨W, hMassMinorant⟩ := hConformal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWRaw := hMassMinorant.2.1
  have hSymm := hMassMinorant.2.2.1
  have hOne := hMassMinorant.2.2.2.2.2.1
  have hFone := hMassMinorant.2.2.2.2.2.2.1
  have hDecrease := hMassMinorant.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨f, hResponse⟩ := hMassMinorant.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hfAE := hResponse.1
  have hload := hResponse.2.1
  have hbounds := hResponse.2.2.2.1
  obtain ⟨W2, hCorrectedMass⟩ := hResponse.2.2.2.2.2
  have hW2Raw := hCorrectedMass.2.1
  have hSymm2 := hCorrectedMass.2.2.1
  have hCompare2 := hCorrectedMass.2.2.2.1
  have hOne2 := hCorrectedMass.2.2.2.2.2.1
  have hDecrease2 := hCorrectedMass.2.2.2.2.2.2.2.1
  refine ⟨F,Q,f,W,W2,hval,hFone,hQc,hK,hw,hfAE,hload,hbounds,hWRaw,hW2Raw,
    hSymm,hSymm2,hCompare2,hOne,hOne2,?_⟩
  intro U _ _ b cone base corrector
  dsimp only
  intro L H₂ H₃ H₄ Λ hΛ t X Y η κ a m n₀ d α β γ e₂ e₃ C4 R
  intro ht htR hX hY hunit hη hκ hκbound ha hn hd hmargin hα hβ hγ he₃ hC4
    hconeRadius hkernelRadius hL hSpectrum hdecomp h₂ h₃ h₄ htrace
  let Tc := tripleMap b cone
  let Tk := correctedMap b base corrector
  let K := Dh.compl₁₂ F.toLinearMap F.toLinearMap
  have hKpos (u : H0) : 0≤K u u :=
    LocalMaximalitySourceRayleigh.energy_nonneg Γh hh prh eh eph smh hGH Ah (F u)
  obtain hc | hk := TestForms.two_region_form_witness b Tc Tk K
    (SchurMass.form W.toLinearMap₁₂ one0) (SchurMass.form W2.toLinearMap₁₂ one0)
    L H₂ H₃ H₄ Λ hΛ hKpos ht htR hX hY hunit hη hκ hκbound ha hn hd hmargin
    hα hβ hγ he₃ hC4 hconeRadius hkernelRadius hL hSpectrum hdecomp h₂ h₃ h₄ htrace
  · obtain ⟨u,hu,hm,hr⟩ := hc
    exact hDecrease Λ hΛ (Tc u) (sub_neg.mpr ((div_lt_iff₀ hm).mp hr))
  · obtain ⟨i,hm,hr⟩ := hk
    exact hDecrease2 Λ hΛ (Tk (b i)) (sub_neg.mpr ((div_lt_iff₀ hm).mp hr))
end Bolza.LocalMaximalityCurveTwoRegion

run_cmd do
  for n in [
      ``Bolza.LocalMaximalityCurveTwoRegion.pushForm,
      ``Bolza.LocalMaximalityCurveTwoRegion.pushForm_apply,
      ``Bolza.LocalMaximalityCurveTwoRegion.pushForm_symm,
      ``Bolza.LocalMaximalityCurveTwoRegion.pushForm_positive_total,
      ``Bolza.LocalMaximalityCurveTwoRegion.pushForm_dominated,
      ``Bolza.LocalMaximalityCurveTwoRegion.schur_push,
      ``Bolza.LocalMaximalityCurveTwoRegion.schur_push_apply,
      ``Bolza.LocalMaximalityCurveTwoRegion.tripleMap,
      ``Bolza.LocalMaximalityCurveTwoRegion.tripleMap_apply,
      ``Bolza.LocalMaximalityCurveTwoRegion.tripleMap_basis,
      ``Bolza.LocalMaximalityCurveTwoRegion.correctedMap,
      ``Bolza.LocalMaximalityCurveTwoRegion.correctedMap_basis,
      ``Bolza.LocalMaximalityCurveTwoRegion.matrix_push,
      ``Bolza.LocalMaximalityCurveTwoRegion.two_region_transport] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in body"

#print Bolza.LocalMaximalityCurveTwoRegion.pushForm
#print axioms Bolza.LocalMaximalityCurveTwoRegion.pushForm

#print Bolza.LocalMaximalityCurveTwoRegion.pushForm_apply
#print axioms Bolza.LocalMaximalityCurveTwoRegion.pushForm_apply

#print Bolza.LocalMaximalityCurveTwoRegion.pushForm_symm
#print axioms Bolza.LocalMaximalityCurveTwoRegion.pushForm_symm

#print Bolza.LocalMaximalityCurveTwoRegion.pushForm_positive_total
#print axioms Bolza.LocalMaximalityCurveTwoRegion.pushForm_positive_total

#print Bolza.LocalMaximalityCurveTwoRegion.pushForm_dominated
#print axioms Bolza.LocalMaximalityCurveTwoRegion.pushForm_dominated

#print Bolza.LocalMaximalityCurveTwoRegion.schur_push
#print axioms Bolza.LocalMaximalityCurveTwoRegion.schur_push

#print Bolza.LocalMaximalityCurveTwoRegion.schur_push_apply
#print axioms Bolza.LocalMaximalityCurveTwoRegion.schur_push_apply

#print Bolza.LocalMaximalityCurveTwoRegion.tripleMap
#print axioms Bolza.LocalMaximalityCurveTwoRegion.tripleMap

#print Bolza.LocalMaximalityCurveTwoRegion.tripleMap_apply
#print axioms Bolza.LocalMaximalityCurveTwoRegion.tripleMap_apply

#print Bolza.LocalMaximalityCurveTwoRegion.tripleMap_basis
#print axioms Bolza.LocalMaximalityCurveTwoRegion.tripleMap_basis

#print Bolza.LocalMaximalityCurveTwoRegion.correctedMap
#print axioms Bolza.LocalMaximalityCurveTwoRegion.correctedMap

#print Bolza.LocalMaximalityCurveTwoRegion.correctedMap_basis
#print axioms Bolza.LocalMaximalityCurveTwoRegion.correctedMap_basis

#print Bolza.LocalMaximalityCurveTwoRegion.matrix_push
#print axioms Bolza.LocalMaximalityCurveTwoRegion.matrix_push

#print Bolza.LocalMaximalityCurveTwoRegion.two_region_transport
#print axioms Bolza.LocalMaximalityCurveTwoRegion.two_region_transport

