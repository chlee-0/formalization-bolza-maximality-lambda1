/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartLocalUniformizingBranch

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartWholeUniformizingBranch
open Set Topology Filter MeasureTheory Bundle
open scoped ContDiff Manifold UpperHalfPlane Bundle ENNReal
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
local notation "CR" => 𝓘(ℝ,ℂ)
local notation "CC" => 𝓘(ℂ,ℂ)
local notation "E" => Complex.equivRealProdCLM

variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace ℂ M] [IsManifold CC ω M]
theorem target_locallyPathConnected (d : OpenPartialHomeomorph M ℂ) : LocallyPathConnectedSpace d.target :=
  d.open_target.locallyPathConnectedSpace
attribute [local instance] target_locallyPathConnected

variable (pr : ℍ → M) (cov : IsCoveringMap pr) (c : OpenPartialHomeomorph M ℂ)
    [SimplyConnectedSpace c.target]
    (w0 : c.target) (z : ℍ) (hab : pr z=c.symm w0)

/-- The genuine inverse chart on its entire target, with its actual topology. -/
def chartMap : C(c.target,M) := ⟨fun w => c.symm w,c.continuousOn_symm.domRestrict⟩

/-- The prescribed continuous lift exists on the whole simply connected target. -/
def mapLift : C(c.target,ℍ) :=
  (cov.existsUnique_continuousMap_lifts (chartMap c) w0 z hab).choose

theorem mapLift_base : mapLift pr cov c w0 z hab w0=z :=
  (cov.existsUnique_continuousMap_lifts (chartMap c) w0 z hab).choose_spec.1.1

theorem mapLift_projection (w : c.target) : pr (mapLift pr cov c w0 z hab w)=c.symm w :=
  congrFun (cov.existsUnique_continuousMap_lifts (chartMap c) w0 z hab).choose_spec.1.2 w

/-- Extend by the prescribed point outside the actual target. Holomorphy below
is only asserted on that target; no entire holomorphic H-valued map is claimed. -/
def branch (w : ℂ) : ℍ := by
  classical
  exact if hw : w∈c.target then mapLift pr cov c w0 z hab ⟨w,hw⟩ else z

theorem branch_eq (w : ℂ) (hw : w∈c.target) :
    branch pr cov c w0 z hab w=mapLift pr cov c w0 z hab ⟨w,hw⟩ := by
  classical
  simp only [branch,dite_eq_left hw]

theorem branch_base : branch pr cov c w0 z hab w0=z := by
  rw [branch_eq pr cov c w0 z hab w0 w0.property]
  exact mapLift_base pr cov c w0 z hab

theorem branch_projection (w : ℂ) (hw : w∈c.target) :
    pr (branch pr cov c w0 z hab w)=c.symm w := by
  rw [branch_eq pr cov c w0 z hab w hw]
  exact mapLift_projection pr cov c w0 z hab ⟨w,hw⟩

theorem branch_continuous : ContinuousOn (branch pr cov c w0 z hab) c.target := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have he : (fun w : c.target => branch pr cov c w0 z hab w)=mapLift pr cov c w0 z hab := by
    funext w
    exact branch_eq pr cov c w0 z hab w w.property
  change Continuous (fun w : c.target => branch pr cov c w0 z hab w)
  rw [he]
  exact (mapLift pr cov c w0 z hab).continuous

/-- The whole-domain lift is holomorphic because it locally agrees with actual
complex cover inverses. No analytic-continuation correctness premise is supplied. -/
theorem branch_holomorphic (cs : IsLocalDiffeomorph CC CC ω pr)
    (hc : c∈IsManifold.maximalAtlas CC ω M) (w : ℂ) (hw : w∈c.target) :
    ContMDiffAt CC CC ω (branch pr cov c w0 z hab) w := by
  let H:=branch pr cov c w0 z hab
  have hH : ContinuousAt H w := (branch_continuous pr cov c w0 z hab).continuousAt (c.open_target.mem_nhds hw)
  have hu := (cs (H w)).localInverse.open_target.mem_nhds (cs (H w)).localInverse_mem_target
  have he : H =ᶠ[𝓝 w] (cs (H w)).localInverse ∘ c.symm := by
    filter_upwards [c.open_target.mem_nhds hw,hH.tendsto.eventually hu] with v hv hvH
    have hi := (cs (H w)).localInverse_left_inv hvH
    rw [branch_projection pr cov c w0 z hab v hv] at hi
    exact hi.symm
  have hi := (cs (H w)).contMDiffAt_localInverse
  rw [branch_projection pr cov c w0 z hab w hw] at hi
  exact (hi.comp w (contMDiffAt_symm_of_mem_maximalAtlas hc hw)).congr_of_eventuallyEq he

theorem branch_differentiable (cs : IsLocalDiffeomorph CC CC ω pr)
    (hc : c∈IsManifold.maximalAtlas CC ω M) (w : ℂ) (hw : w∈c.target) :
    DifferentiableAt ℂ (ThinPartUniformizingCoefficient.ambient (branch pr cov c w0 z hab)) w := by
  have hh := (UpperHalfPlane.contMDiff_coe (branch pr cov c w0 z hab w)).comp w
    (branch_holomorphic pr cov c w0 z hab cs hc w hw)
  exact (contMDiffAt_iff_contDiffAt.mp hh).differentiableAt (by simp)

/-- An inverse branch of a genuine chart is injective on the entire target. -/
theorem branch_injective : Set.InjOn (branch pr cov c w0 z hab) c.target := by
  intro a ha b hb he
  have hh := congrArg pr he
  rw [branch_projection pr cov c w0 z hab a ha,branch_projection pr cov c w0 z hab b hb] at hh
  have hh' := congrArg c hh
  simpa only [c.right_inv ha,c.right_inv hb] using hh'

/-- The prescribed point determines this entire branch, without coherent group lifts. -/
theorem branch_unique (K : ℂ → ℍ) (hk : ContinuousOn K c.target)
    (hp : ∀ w∈c.target,pr (K w)=c.symm w) (hb : K w0=z) :
    ∀ w∈c.target,K w=branch pr cov c w0 z hab w := by
  have he := cov.eq_of_comp_eq hk.domRestrict (mapLift pr cov c w0 z hab).continuous
    (g₁ := fun w : c.target => K w) (g₂ := mapLift pr cov c w0 z hab)
    (by funext w;exact (hp w w.property).trans (mapLift_projection pr cov c w0 z hab w).symm)
    w0 (hb.trans (mapLift_base pr cov c w0 z hab).symm)
  intro w hw
  rw [branch_eq pr cov c w0 z hab w hw]
  exact congrFun he ⟨w,hw⟩

theorem real_branch_projection (p : Plane) (hp : p∈(ThinPartRealModel.chart c).target) :
    pr (ThinPartUniformizingCoefficient.planeLift (branch pr cov c w0 z hab) p)=
      (ThinPartRealModel.chart c).symm p := by
  have ht : (E).symm p∈c.target := by
    rw [ThinPartRealModel.chart_target] at hp
    obtain ⟨w,hw,he⟩ := hp
    change E w=p at he
    rw [←he,(E).symm_apply_apply]
    exact hw
  exact branch_projection pr cov c w0 z hab _ ht

theorem real_branch_differentiable (cs : IsLocalDiffeomorph CC CC ω pr)
    (hc : c∈IsManifold.maximalAtlas CC ω M) (p : Plane) (hp : p∈(ThinPartRealModel.chart c).target) :
    DifferentiableAt ℂ (ThinPartUniformizingCoefficient.ambient (branch pr cov c w0 z hab)) ((E).symm p) := by
  have ht : (E).symm p∈c.target := by
    rw [ThinPartRealModel.chart_target] at hp
    obtain ⟨w,hw,he⟩ := hp
    change E w=p at he
    rw [←he,(E).symm_apply_apply]
    exact hw
  exact branch_differentiable pr cov c w0 z hab cs hc _ ht

section OriginalMetric
variable [ChartedSpace Plane M] [IsManifold P ω M]
    [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun y : M => TangentSpace P y)]
variable (cs : IsLocalDiffeomorph CC CC ω pr) (rs : IsLocalDiffeomorph CR P ω pr)
    (hg : ∀ (w : ℍ) (u v : TangentSpace CR w),
      inner ℝ (mfderiv CR P pr w u) (mfderiv CR P pr w v)=
        upperMetric w (ThinPartFermiCovering.realTangent w u) (ThinPartFermiCovering.realTangent w v))

include cs rs hg

/-- No branch or branch-correctness premise remains in the derived original
metric coefficient. Both actual cover model laws still refer to the same pr. -/
theorem source_metric (hc : c∈IsManifold.maximalAtlas CC ω M)
    (p : Plane) (hp : p∈(ThinPartRealModel.chart c).target) (u v : Plane) :
    inner ℝ (mfderiv P P (ThinPartRealModel.chart c).symm p u)
      (mfderiv P P (ThinPartRealModel.chart c).symm p v)=
        ThinPartUniformizingCoefficient.coefficient (branch pr cov c w0 z hab) p*(u.1*v.1+u.2*v.2) :=
  ThinPartUniformizingCoefficient.source_metric pr rs (ThinPartRealModel.chart c) (branch pr cov c w0 z hab)
    (real_branch_differentiable pr cov c w0 z hab cs hc) (real_branch_projection pr cov c w0 z hab) hg p hp u v

theorem coefficient_positive (hc : c∈IsManifold.maximalAtlas CC ω M)
    (hr : ThinPartRealModel.chart c∈IsManifold.maximalAtlas P ω M)
    (p : Plane) (hp : p∈(ThinPartRealModel.chart c).target) :
    0<ThinPartUniformizingCoefficient.coefficient (branch pr cov c w0 z hab) p :=
  ThinPartUniformizingCoefficient.coefficient_positive pr rs (ThinPartRealModel.chart c) (branch pr cov c w0 z hab)
    (real_branch_differentiable pr cov c w0 z hab cs hc) (real_branch_projection pr cov c w0 z hab) hg
    hr p hp

theorem coefficient_density (hc : c∈IsManifold.maximalAtlas CC ω M)
    (hr : ThinPartRealModel.chart c∈IsManifold.maximalAtlas P ω M)
    (p : Plane) (hp : p∈(ThinPartRealModel.chart c).target) :
    ThinPartSourceChartGram.density (ThinPartRealModel.chart c).symm p=
      ThinPartUniformizingCoefficient.coefficient (branch pr cov c w0 z hab) p :=
  ThinPartUniformizingCoefficient.coefficient_density pr rs (ThinPartRealModel.chart c) (branch pr cov c w0 z hab)
    (real_branch_differentiable pr cov c w0 z hab cs hc) (real_branch_projection pr cov c w0 z hab) hg
    hr p hp

end OriginalMetric
section ActualSource
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [ChartedSpace ℂ M] [IsManifold CC ω M]
    [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun y : M => TangentSpace P y)] [CompactSpace M]
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → M) (e : Ambient Γ ≃ₜ M)
    (ep : ∀ z,e (ambientProjection Γ z)=pr z) (cov : IsCoveringMap pr) (sm : IsLocalDiffeomorph CR P ω pr) (cs : IsLocalDiffeomorph CC CC ω pr)
    (hg : ∀ (z : ℍ) (u v : TangentSpace CR z),
      inner ℝ (mfderiv CR P pr z u) (mfderiv CR P pr z v)=
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e
include h ep sm hg cs

/-- The constructed whole-chart inverse branch supplies the original Laplacian. -/
theorem source_laplacian :
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
      (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
      IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
    ∀ (c : OpenPartialHomeomorph M ℂ) (hc : c∈IsManifold.maximalAtlas CC ω M)
      (hr : ThinPartRealModel.chart c∈IsManifold.maximalAtlas P ω M)
      [SimplyConnectedSpace c.target] (w0 : c.target) (z : ℍ) (hab : pr z=c.symm w0)
      (g : M → ℝ),ContMDiff P 𝓘(ℝ,ℝ) ∞ g → ∀ p∈(ThinPartRealModel.chart c).target,
        ThinPartSourceSmooth.laplacian Γ h e g ((ThinPartRealModel.chart c).symm p)=
          ThinPartConformalLaplacian.flatLaplacian (g ∘ (ThinPartRealModel.chart c).symm) p/
            ThinPartUniformizingCoefficient.coefficient (branch pr cov c w0 z hab) p := by
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
    (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
  intro c hc hr _ w0 z hab g hs p hp
  exact ThinPartUniformizingCoefficient.source_laplacian Γ h pr e ep sm hg
    (ThinPartRealModel.chart c) hr (branch pr cov c w0 z hab)
    (real_branch_differentiable pr cov c w0 z hab cs hc) (real_branch_projection pr cov c w0 z hab) g hs p hp

/-- The original whole chart is retained and its branch constructed. All three physical
integrands use their derived metric coefficient; no branch or integral law is supplied. -/
theorem source_budget_integrals :
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
      (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
      IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
    ∀ {ι : Type*} [Fintype ι] (c : OpenPartialHomeomorph M ℂ)
      (hc : c∈IsManifold.maximalAtlas CC ω M)
      (hr : ThinPartRealModel.chart c∈IsManifold.maximalAtlas P ω M)
      [SimplyConnectedSpace c.target] (w0 : c.target) (z : ℍ) (hab : pr z=c.symm w0),
      ∀ (g : ι → M → ℝ),(∀ i,ContMDiff P 𝓘(ℝ,ℝ) ∞ (g i)) → ∀ sigma : ℝ,
        let d:=ThinPartRealModel.chart c
        let H:=branch pr cov c w0 z hab
        (∫ y in d.source,ThinPartChamberBudgets.massDensity g y ∂μ)=
          ∑ i,∫ p in d.target,ThinPartUniformizingCoefficient.coefficient H p*(g i (d.symm p))^2 ∧
        (∫ y in d.source,ThinPartChamberBudgets.energyDensity Γ h e g y ∂μ)=
          ∑ i,∫ p in d.target,(fderiv ℝ (g i ∘ d.symm) p (1,0))^2+(fderiv ℝ (g i ∘ d.symm) p (0,1))^2 ∧
        (∫ y in d.source,ThinPartChamberBudgets.residualDensity Γ h e g sigma y ∂μ)=
          ∑ i,∫ p in d.target,ThinPartUniformizingCoefficient.coefficient H p*
            (ThinPartConformalLaplacian.flatLaplacian (g i ∘ d.symm) p/
              ThinPartUniformizingCoefficient.coefficient H p-sigma*g i (d.symm p))^2 := by
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
    (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
  intro ι _ c hc hr _ w0 z hab g hs sigma
  exact ThinPartUniformizingCoefficient.source_budget_integrals Γ h pr e ep sm hg
    (ThinPartRealModel.chart c) hr (branch pr cov c w0 z hab)
    (real_branch_differentiable pr cov c w0 z hab cs hc) (real_branch_projection pr cov c w0 z hab) g hs sigma
end ActualSource

/-- The actual identity H-cover provides a nonempty whole-domain model. -/
theorem identity_covering : IsCoveringMap (fun w : ℍ => w) := by
  intro x
  exact IsClosedMap.isEvenlyCovered_of_openPartialHomeomorph (f := fun w : ℍ => w) IsClosedMap.id
    (by simpa using Set.finite_singleton x)
    (fun y _ => ⟨OpenPartialHomeomorph.refl ℍ,Set.mem_univ y,rfl⟩)

theorem native_chart_target (a : ℍ) : (chartAt ℂ a).target=Set.range ((↑) : ℍ → ℂ) := by
  change (UpperHalfPlane.isOpenEmbedding_coe.toOpenPartialHomeomorph ((↑) : ℍ → ℂ)).target=_
  simp

/-- The genuine native complex chart target is simply connected. -/
theorem native_target_simplyConnected (a : ℍ) : SimplyConnectedSpace (chartAt ℂ a).target := by
  rw [native_chart_target]
  exact UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace

def identityBranch (a : ℍ) : ℂ → ℍ := by
  letI := native_target_simplyConnected a
  let d:=chartAt ℂ a
  let w0 : d.target:=⟨d a,d.map_source (mem_chart_source ℂ a)⟩
  exact branch (fun w : ℍ => w) identity_covering d w0 a (d.left_inv (mem_chart_source ℂ a)).symm

theorem identity_branch_projection (a : ℍ) (w : ℂ) (hw : w∈(chartAt ℂ a).target) :
    identityBranch a w=(chartAt ℂ a).symm w := by
  letI := native_target_simplyConnected a
  exact branch_projection (fun w : ℍ => w) identity_covering (chartAt ℂ a)
    ⟨(chartAt ℂ a) a,(chartAt ℂ a).map_source (mem_chart_source ℂ a)⟩ a
    ((chartAt ℂ a).left_inv (mem_chart_source ℂ a)).symm w hw

/-- The constructed whole branch has the literal inverse-height-squared metric
coefficient, so its value varies with actual positive height. -/
theorem identity_coefficient (a b : ℍ) :
    ThinPartUniformizingCoefficient.coefficient (identityBranch a) (E (b : ℂ))=1/b.im^2 := by
  have hw : (b : ℂ)∈(chartAt ℂ a).target := by
    rw [native_chart_target]
    exact ⟨b,rfl⟩
  have he : ThinPartUniformizingCoefficient.ambient (identityBranch a) =ᶠ[𝓝 (b : ℂ)] id := by
    filter_upwards [(chartAt ℂ a).open_target.mem_nhds hw] with w hw'
    change (identityBranch a w : ℂ)=w
    rw [identity_branch_projection a w hw']
    exact (chartAt ℂ a).right_inv hw'
  have hd : deriv (ThinPartUniformizingCoefficient.ambient (identityBranch a)) (b : ℂ)=1 := by
    rw [he.deriv_eq]
    simp
  have hh : (identityBranch a (b : ℂ)).im=b.im := congrArg Complex.im he.eq_of_nhds
  simp only [ThinPartUniformizingCoefficient.coefficient,ContinuousLinearEquiv.symm_apply_apply,hd]
  change Complex.normSq (1 : ℂ)/(identityBranch a (b : ℂ)).im^2=1/b.im^2
  rw [hh]
  norm_num
end Bolza.ThinPartWholeUniformizingBranch
