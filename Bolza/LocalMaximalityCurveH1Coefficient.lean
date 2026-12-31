/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityCurveCoefficientAdmission
public import Bolza.LocalMaximalityModelTangent
public import Bolza.LocalMaximalityCurveDensityTransport
public import Bolza.LocalMaximalitySourceGradientLinearity
public import Bolza.LocalMaximalitySourceMeanZero
public import Bolza.LocalMaximalityL2Representative
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurveH1Coefficient
open Topology Set Filter MeasureTheory Bundle
open scoped ContDiff Manifold UpperHalfPlane ENNReal InnerProductSpace
open GluedCurve CurveAtlas ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
open LocalMaximalityCurveCoefficient LocalMaximalityCurveCoefficientAdmission
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
variable (cover : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)

/-- Actual real-model tangent values are sent through the literal identity derivative. -/
def raw (V : Space → Plane) : Space → ℂ := by
  letI := ThinPartRealModel.chartedSpace Space
  exact coefficient cover rho (fun p => LocalMaximalityModelMetric.tangentEquiv p (V p))

theorem raw_congr_ae (vol : Measure Space) (V W : Space → Plane) (h : V =ᵐ[vol] W) :
    raw cover rho V =ᵐ[vol] raw cover rho W := by
  letI := ThinPartRealModel.chartedSpace Space
  filter_upwards [h] with p hp
  obtain ⟨j,hj⟩ := cover.mem_cell p
  change coefficient cover rho _ p=coefficient cover rho _ p
  rw [coefficient_of_mem cover rho _ hj,coefficient_of_mem cover rho _ hj,hp]

theorem raw_add (V W : Space → Plane) :
    raw cover rho (fun p => V p+W p)=raw cover rho V+raw cover rho W := by
  letI := ThinPartRealModel.chartedSpace Space
  funext p
  change coefficient cover rho (fun p => LocalMaximalityModelMetric.tangentEquiv p (V p+W p)) p=_
  simp only [map_add]
  exact coefficient_add cover rho _ _ p

theorem raw_smul (c : ℝ) (V : Space → Plane) :
    raw cover rho (fun p => c • V p)=c • raw cover rho V := by
  letI := ThinPartRealModel.chartedSpace Space
  funext p
  change coefficient cover rho (fun p => LocalMaximalityModelMetric.tangentEquiv p (c • V p)) p=_
  simp only [map_smul]
  exact coefficient_smul cover rho c _ p

variable [g0 : RiemannianBundle (fun p : Space => TangentSpace C p)]
  [IsContinuousRiemannianBundle ℂ (fun p : Space => TangentSpace C p)]
  (hr : FrameChange.Compatible rho)
  (hbase : ∀ p (v w : TangentSpace C p),g0.g.inner p v w=FrameChange.assembledMetric cover rho p v w)
include hr hbase in
theorem raw_measurable (V : Space → Plane)
    (hV : letI := ThinPartRealModel.chartedSpace Space
      letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
      @Measurable Space (TangentBundle P Space) inferInstance (borel _)
        (fun p => (⟨p,V p⟩ : TangentBundle P Space))) :
    Measurable (raw cover rho V) := by
  letI := ThinPartRealModel.chartedSpace Space
  exact coefficient_measurable cover rho hr hbase _
    (LocalMaximalityModelTangent.section_measurable V hV)

include hr hbase in
theorem raw_norm (V : Space → Plane) (p : Space) :
    letI := ThinPartRealModel.chartedSpace Space
    letI := LocalMaximalityModelMetric.bundle (gC := g0)
    4*‖raw cover rho V p‖^2=@norm (TangentSpace P p) _ (V p)^2 := by
  letI := ThinPartRealModel.chartedSpace Space
  letI := LocalMaximalityModelMetric.bundle (gC := g0)
  rw [← real_inner_self_eq_norm_sq (F := TangentSpace P p),LocalMaximalityModelMetric.inner_eq (gC := g0)]
  exact coefficient_norm cover rho hr hbase _ p

include hr hbase in
theorem raw_memLp (vol : Measure Space) (V : Space → Plane)
    (hV : letI := ThinPartRealModel.chartedSpace Space
      letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
      @Measurable Space (TangentBundle P Space) inferInstance (borel _)
        (fun p => (⟨p,V p⟩ : TangentBundle P Space)))
    (henergy : letI := ThinPartRealModel.chartedSpace Space
      letI := LocalMaximalityModelMetric.bundle (gC := g0)
      Integrable (fun p => @norm (TangentSpace P p) _ (V p)^2) vol) :
    MemLp (raw cover rho V) 2 vol := by
  apply (memLp_two_iff_integrable_sq_norm (raw_measurable cover rho hr hbase V hV).aestronglyMeasurable).mpr
  apply (henergy.div_const 4).congr
  exact Filter.Eventually.of_forall (fun p => by
    have h := raw_norm cover rho hr hbase V p
    nlinarith)

variable (pr : ℍ → Space)
  (sm : letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    IsLocalDiffeomorph C P ω pr)
  (hg : ∀ (z : ℍ) (v w : TangentSpace C z),g0.g.inner (pr z)
    (mfderiv C C pr z v) (mfderiv C C pr z w)=
      upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z w))
  (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (e : Ambient Γ ≃ₜ Space)
  (ep : ∀ z,e (ambientProjection Γ z)=pr z) (A : ThinPartAmbientL2.Cover Γ h)
include hr hbase sm hg ep in
/-- Full actual source H1 has a derived real-linear normalized L2 coefficient map
and a pointwise-linear representative section with the same AE values. -/
theorem quotient_admission :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := g0)
    let hG := LocalMaximalityCurveDensityRegularity.cover_isometry g0 pr sm hg
    let H := ThinPartSourceH1.ScalarH1 Γ h pr e ep sm hG A
    let vol := LocalMaximalityCurveDensityTransport.sourceVolume g0 Γ h e
    let G := ThinPartSourceH1.gradient Γ h pr e ep sm hG A
    ∃ d : H →ₗ[ℝ] Lp ℂ 2 vol,
      (∀ u,MemLp (raw cover rho (G u)) 2 vol) ∧
      (∀ u,d u =ᵐ[vol] raw cover rho (G u)) ∧
      ∃ D : H →ₗ[ℝ] (Space → ℂ),
        (∀ u,MemLp (D u) 2 vol) ∧ (∀ u,D u =ᵐ[vol] raw cover rho (G u)) := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := g0)
  let hG := LocalMaximalityCurveDensityRegularity.cover_isometry g0 pr sm hg
  let H := ThinPartSourceH1.ScalarH1 Γ h pr e ep sm hG A
  let vol := LocalMaximalityCurveDensityTransport.sourceVolume g0 Γ h e
  let G := ThinPartSourceH1.gradient Γ h pr e ep sm hG A
  have hmem (u : H) : MemLp (raw cover rho (G u)) 2 vol := by
    have hs := ThinPartSourceH1.gradient_spec Γ h pr e ep sm hG A u
    exact raw_memLp cover rho hr hbase vol (G u) hs.1 hs.2.1
  let d : H →ₗ[ℝ] Lp ℂ 2 vol :=
    { toFun := fun u => (hmem u).toLp (raw cover rho (G u))
      map_add' := by
        intro u v
        apply Lp.ext
        have ha := raw_congr_ae cover rho vol (G (u+v)) (fun p => G u p+G v p)
          (LocalMaximalitySourceGradientLinearity.gradient_add Γ h pr e ep sm hG A u v)
        rw [raw_add] at ha
        filter_upwards [(hmem (u+v)).coeFn_toLp,(hmem u).coeFn_toLp,(hmem v).coeFn_toLp,
          Lp.coeFn_add ((hmem u).toLp _) ((hmem v).toLp _),ha] with p h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h4 h5
        rw [h1,h4,h2,h3]
        exact h5
      map_smul' := by
        intro c u
        apply Lp.ext
        have ha := raw_congr_ae cover rho vol (G (c • u)) (fun p => c • G u p)
          (LocalMaximalitySourceGradientLinearity.gradient_smul Γ h pr e ep sm hG A c u)
        rw [raw_smul] at ha
        filter_upwards [(hmem (c • u)).coeFn_toLp,(hmem u).coeFn_toLp,
          Lp.coeFn_smul c ((hmem u).toLp _),ha] with p h1 h2 h3 h4
        simp only [RingHom.id_apply]
        simp only [Pi.smul_apply] at h3 h4
        rw [h1,h3,h2]
        exact h4 }
  refine ⟨d,hmem,fun u => (hmem u).coeFn_toLp,
    LocalMaximalityL2Representative.representatives vol d,
    LocalMaximalityL2Representative.representatives_memLp vol d,?_⟩
  intro u
  exact (LocalMaximalityL2Representative.representatives_ae vol d u).trans (hmem u).coeFn_toLp

include hr hbase sm hg ep in
/-- Restriction uses the already defined actual baseline mean-zero graph. -/
theorem mean_zero_admission :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := g0)
    let hG := LocalMaximalityCurveDensityRegularity.cover_isometry g0 pr sm hg
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective Γ pr e ep)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    let W := LocalMaximalitySourceMeanZero.meanZero Γ h pr e ep sm hG A
    let vol := LocalMaximalityCurveDensityTransport.sourceVolume g0 Γ h e
    let G := ThinPartSourceH1.gradient Γ h pr e ep sm hG A
    ∃ d : W →ₗ[ℝ] Lp ℂ 2 vol, ∃ D : W →ₗ[ℝ] (Space → ℂ),
      (∀ u,MemLp (D u) 2 vol) ∧
      (∀ u,d u =ᵐ[vol] raw cover rho (G u.val)) ∧
      (∀ u,D u =ᵐ[vol] raw cover rho (G u.val)) := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := g0)
  let hG := LocalMaximalityCurveDensityRegularity.cover_isometry g0 pr sm hg
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hG
    (LocalMaximalityCurveDensityTransport.sourceCover_surjective Γ pr e ep)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let W := LocalMaximalitySourceMeanZero.meanZero Γ h pr e ep sm hG A
  obtain ⟨d,hm,hd,D,hD,hDa⟩ := quotient_admission cover rho hr hbase pr sm hg Γ h e ep A
  exact ⟨d.comp W.subtype,D.comp W.subtype,fun u => hD u.val,
    fun u => hd u.val,fun u => hDa u.val⟩
end Bolza.LocalMaximalityCurveH1Coefficient

run_cmd do
  for n in [``Bolza.LocalMaximalityCurveH1Coefficient.raw,
      ``Bolza.LocalMaximalityCurveH1Coefficient.raw_congr_ae,
      ``Bolza.LocalMaximalityCurveH1Coefficient.raw_add,
      ``Bolza.LocalMaximalityCurveH1Coefficient.raw_smul,
      ``Bolza.LocalMaximalityCurveH1Coefficient.raw_measurable,
      ``Bolza.LocalMaximalityCurveH1Coefficient.raw_norm,
      ``Bolza.LocalMaximalityCurveH1Coefficient.raw_memLp,
      ``Bolza.LocalMaximalityCurveH1Coefficient.quotient_admission,
      ``Bolza.LocalMaximalityCurveH1Coefficient.mean_zero_admission] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
