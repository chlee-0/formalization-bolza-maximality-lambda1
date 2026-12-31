/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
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
namespace Bolza.LocalMaximalityCurveWeakPositive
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


/-- The SAME shifted D, values, F and Q admit negative tests and nonnegative L2-load solutions. -/
theorem weak_positive_transport (A0 : ThinPartAmbientL2.Cover Γ0 h0) (Ah : ThinPartAmbientL2.Cover Γh hh)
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
          ∀ᵐ p ∂μ0,0≤(Q.solve (lf f)).val p)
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
  obtain ⟨hm2,D,hD,hAE,he,hbaseD,values,hv,hvalues,F,Q,hval,hK,hw,hQc,hrelative,hs,hweak,hsol,hres,hpair⟩ :=
    LocalMaximalityCurveShifted.shifted_transport mu hc cover rho hr hbase phi hsmall
      pr0 prh sm0 smh hg0 hgh Γ0 Γh h0 hh e0 eh ep0 eph A0 Ah k hk hk1 cs hcs hmu hm
  have hnegative (u : H0) : ∃ n : H0,
      (n.val : Space → ℝ)=ᵐ[μ0] (fun p => min (u.val p) 0) ∧
      (∀ᵐ p ∂μ0,V n p=if u.val p<0 then V u p else 0) ∧
      values n =ᵐ[μ0] (fun p => min (values u p) 0) ∧
      D n =ᵐ[μ0] (fun p => if values u p<0 then D u p else 0) ∧
      Q.form u n=Q.form n n := by
    letI := G0
    obtain ⟨n,hn,hGn⟩ := LocalMaximalitySourceNegativeH1.negative_admission
      Γ0 h0 pr0 e0 ep0 sm0 hG0 A0 u
    have hvaln : values n =ᵐ[μ0] (fun p => min (values u p) 0) := by
      filter_upwards [hvalues n,hvalues u,hn] with p hn' hu' hp
      change n.val p=min (u.val p) 0 at hp
      rw [hn',hu',hp]
    have hDn : D n =ᵐ[μ0] (fun p => if values u p<0 then D u p else 0) := by
      have hraw := LocalMaximalityCurveH1Coefficient.raw_congr_ae cover rho μ0 (V n)
        (fun p => if u.val p<0 then V u p else 0) hGn
      filter_upwards [hAE n,hAE u,hvalues u,hraw] with p hn' hu' he' hp
      rw [hn',hp,he']
      obtain ⟨j,hj⟩ := cover.mem_cell p
      change LocalMaximalityCurveCoefficient.coefficient cover rho _ p=(if _ then _ else _)
      rw [LocalMaximalityCurveCoefficient.coefficient_of_mem cover rho _ hj]
      by_cases hneg : u.val p<0
      · simp only [if_pos hneg]
        rw [hu']
        change _=LocalMaximalityCurveCoefficient.coefficient cover rho
          (fun q => LocalMaximalityModelMetric.tangentEquiv q (V u q)) p
        exact (LocalMaximalityCurveCoefficient.coefficient_of_mem cover rho
          (fun q => LocalMaximalityModelMetric.tangentEquiv q (V u q)) hj).symm
      · simp only [if_neg hneg,map_zero]
        simp only [LocalMaximalityCurveCoefficient.localCoefficient,LocalConformalFrame.coordinates,map_zero,mul_zero]
    have hKin : (∫ p,K u n p ∂μ0)=(∫ p,K n n p ∂μ0) := by
      apply integral_congr_ae
      filter_upwards [hGn] with p hp
      change V n p=(if u.val p<0 then V u p else 0) at hp
      by_cases hneg : u.val p<0
      · simp only [if_pos hneg] at hp
        simp only [K,hp]
      · simp only [if_neg hneg] at hp
        simp only [K,hp,map_zero]
    have hMin : (∫ p,(cs*KernelForm.weight (BeltramiEnergy.selected cover mu) p)*u.val p*n.val p ∂μ0)=
        ∫ p,(cs*KernelForm.weight (BeltramiEnergy.selected cover mu) p)*n.val p*n.val p ∂μ0 := by
      apply integral_congr_ae
      filter_upwards [hn] with p hp
      change n.val p=min (u.val p) 0 at hp
      rw [hp]
      by_cases hneg : u.val p≤0
      · rw [min_eq_left hneg]
      · rw [min_eq_right (le_of_not_ge hneg)]
        ring
    refine ⟨n,hn,hGn,hvaln,hDn,?_⟩
    rw [(hw u n).2,(hw n n).2,(hK u n).2,(hK n n).2,hKin,hMin]
  refine ⟨hm2,D,hD,hAE,he,hbaseD,values,hv,hvalues,F,Q,hval,hK,hw,hQc,hrelative,hs,
    hweak,hsol,hres,hpair,hnegative,?_⟩
  intro f hf
  let u := Q.solve (lf f)
  obtain ⟨n,hn,hGn,hvn,hDn,hQn⟩ := hnegative u
  have hload : lf f n=∫ p,f p*n.val p ∂μ0 := by
    letI := G0
    exact (LocalMaximalitySourceShifted.load_apply Γ0 h0 pr0 e0 ep0 sm0 hG0 A0 f n).2
  have hnonpos : Q.form n n≤0 := by
    rw [← hQn]
    change Q.form (Q.solve (lf f)) n≤0
    rw [Q.solve_weak,hload]
    apply integral_nonpos_of_ae
    filter_upwards [hf,hn] with p hp hn'
    exact mul_nonpos_of_nonneg_of_nonpos hp (by rw [hn']; exact min_le_right _ _)
  have hn0 : n=0 := by
    by_contra hne
    have hnp : 0<‖n‖ := norm_pos_iff.mpr hne
    have hpos := mul_pos (mul_pos Q.c_pos hnp) hnp
    exact (not_lt_of_ge ((Q.coercive n).trans hnonpos)) hpos
  rw [hn0] at hn
  filter_upwards [hn,Lp.coeFn_zero ℝ 2 μ0] with p hp hz
  change (0 : Lp ℝ 2 μ0) p=min (u.val p) 0 at hp
  rw [hz] at hp
  have hh := min_le_left (u.val p) 0
  rw [← hp] at hh
  exact hh
end Bolza.LocalMaximalityCurveWeakPositive
run_cmd do
  let i ← Lean.getConstInfo ``Bolza.LocalMaximalityCurveWeakPositive.weak_positive_transport
  if i.type.hasSorry then Lean.throwError "recovery in type"
  if let some e := i.value? then
    if e.hasSorry then Lean.throwError "recovery in body"
