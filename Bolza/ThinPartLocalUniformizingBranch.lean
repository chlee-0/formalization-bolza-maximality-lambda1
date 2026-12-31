/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartUniformizingCoefficient

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartLocalUniformizingBranch
open Set Topology Filter MeasureTheory Bundle
open scoped ContDiff Manifold UpperHalfPlane Bundle ENNReal
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
local notation "CR" => 𝓘(ℝ,ℂ)
local notation "CC" => 𝓘(ℂ,ℂ)
local notation "E" => Complex.equivRealProdCLM

variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace ℂ M] [IsManifold CC ω M]
variable (pr : ℍ → M) (cs : IsLocalDiffeomorph CC CC ω pr)
    (c : OpenPartialHomeomorph M ℂ) (z : ℍ)

/-- Restrict a genuine complex chart to the actual source of the chosen cover inverse. -/
def localChart : OpenPartialHomeomorph M ℂ := c.restr (cs z).localInverse.source

/-- The literal complex-to-plane model change of that restricted chart. -/
def realChart : OpenPartialHomeomorph M Plane := ThinPartRealModel.chart (localChart pr cs c z)

/-- Construct the actual H-valued branch from the library's complex local inverse. -/
def branch : ℂ → ℍ := (cs z).localInverse ∘ (localChart pr cs c z).symm

theorem localChart_source : (localChart pr cs c z).source=c.source ∩ (cs z).localInverse.source :=
  c.restr_source' _ (cs z).localInverse.open_source

theorem localChart_maximal (hc : c∈IsManifold.maximalAtlas CC ω M) :
    localChart pr cs c z∈IsManifold.maximalAtlas CC ω M :=
  restr_mem_maximalAtlas (contDiffGroupoid ω CC) hc (cs z).localInverse.open_source

theorem center_mem_source (hz : pr z∈c.source) : pr z∈(localChart pr cs c z).source := by
  rw [localChart_source]
  exact ⟨hz,(cs z).localInverse_mem_source⟩

theorem branch_projection (w : ℂ) (hw : w∈(localChart pr cs c z).target) :
    pr (branch pr cs c z w)=(localChart pr cs c z).symm w := by
  apply (cs z).localInverse_right_inv
  have hs := (localChart pr cs c z).map_target hw
  rw [localChart_source] at hs
  exact hs.2

/-- This branch is prescribed at the chosen actual preimage, not merely some lift. -/
theorem branch_center (hz : pr z∈c.source) : branch pr cs c z (c (pr z))=z := by
  have hs := center_mem_source pr cs c z hz
  have he := (localChart pr cs c z).left_inv hs
  change (cs z).localInverse ((localChart pr cs c z).symm ((localChart pr cs c z) (pr z)))=z
  rw [he]
  exact (cs z).localInverse_left_inv (cs z).localInverse_mem_target

/-- Complex holomorphy is derived on the actual restricted chart target. -/
theorem branch_holomorphic (hc : c∈IsManifold.maximalAtlas CC ω M)
    (w : ℂ) (hw : w∈(localChart pr cs c z).target) :
    ContMDiffAt CC CC ω (branch pr cs c z) w := by
  have hs := (localChart pr cs c z).map_target hw
  rw [localChart_source] at hs
  have hi := (cs z).contMDiffOn_localInverse.contMDiffAt
    ((cs z).localInverse.open_source.mem_nhds hs.2)
  exact hi.comp w (contMDiffAt_symm_of_mem_maximalAtlas (localChart_maximal pr cs c z hc) hw)

/-- The actual branch's complex-coordinate derivative is admitted, without a
supplied branch regularity or commuting equation. -/
theorem branch_differentiable (hc : c∈IsManifold.maximalAtlas CC ω M)
    (w : ℂ) (hw : w∈(localChart pr cs c z).target) :
    DifferentiableAt ℂ (ThinPartUniformizingCoefficient.ambient (branch pr cs c z)) w := by
  have hh := (UpperHalfPlane.contMDiff_coe (branch pr cs c z w)).comp w
    (branch_holomorphic pr cs c z hc w hw)
  exact (contMDiffAt_iff_contDiffAt.mp hh).differentiableAt (by simp)

theorem realChart_target (p : Plane) : p∈(realChart pr cs c z).target ↔
    (E).symm p∈(localChart pr cs c z).target := by
  rw [realChart,ThinPartRealModel.chart_target]
  change p∈(E) '' (localChart pr cs c z).target ↔ _
  constructor
  · rintro ⟨w,hw,he⟩
    rw [←he]
    rw [(E).symm_apply_apply]
    exact hw
  · intro hp
    exact ⟨(E).symm p,hp,(E).apply_symm_apply p⟩

theorem realChart_inverse (p : Plane) :
    (realChart pr cs c z).symm p=(localChart pr cs c z).symm ((E).symm p) := rfl

theorem real_branch_projection (p : Plane) (hp : p∈(realChart pr cs c z).target) :
    pr (ThinPartUniformizingCoefficient.planeLift (branch pr cs c z) p)=(realChart pr cs c z).symm p :=
  branch_projection pr cs c z _ ((realChart_target pr cs c z p).mp hp)

theorem real_branch_differentiable (hc : c∈IsManifold.maximalAtlas CC ω M)
    (p : Plane) (hp : p∈(realChart pr cs c z).target) :
    DifferentiableAt ℂ (ThinPartUniformizingCoefficient.ambient (branch pr cs c z)) ((E).symm p) :=
  branch_differentiable pr cs c z hc _ ((realChart_target pr cs c z p).mp hp)

/-- Restriction commutes with the literal real-plane model change. -/
theorem realChart_restr : realChart pr cs c z=
    (ThinPartRealModel.chart c).restr (cs z).localInverse.source := by
  apply OpenPartialHomeomorph.ext
  · intro y; rfl
  · intro p; rfl
  · change (ThinPartRealModel.chart (localChart pr cs c z)).source=_
    rw [ThinPartRealModel.chart_source,localChart_source,
      (ThinPartRealModel.chart c).restr_source' _ (cs z).localInverse.open_source,ThinPartRealModel.chart_source]

/-- Surjectivity makes these constructed local branches cover the actual source. -/
theorem source_coverage (surj : Function.Surjective pr) (y : M) :
    ∃ z : ℍ,pr z=y ∧ y∈(localChart pr cs (chartAt ℂ y) z).source := by
  obtain ⟨w,hw⟩ := surj y
  refine ⟨w,hw,?_⟩
  have hs := center_mem_source pr cs (chartAt ℂ y) w (by simpa only [hw] using mem_chart_source ℂ y)
  simpa only [hw] using hs

section OriginalMetric
variable [ChartedSpace Plane M] [IsManifold P ω M]
    [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun y : M => TangentSpace P y)]
variable (rs : IsLocalDiffeomorph CR P ω pr)
    (hg : ∀ (w : ℍ) (u v : TangentSpace CR w),
      inner ℝ (mfderiv CR P pr w u) (mfderiv CR P pr w v)=
        upperMetric w (ThinPartFermiCovering.realTangent w u) (ThinPartFermiCovering.realTangent w v))

/-- Compatibility of the actual complex chart with the installed metric atlas
passes to the constructed branch chart by restriction. -/
theorem realChart_maximal (hc : ThinPartRealModel.chart c∈IsManifold.maximalAtlas P ω M) :
    realChart pr cs c z∈IsManifold.maximalAtlas P ω M := by
  rw [realChart_restr]
  exact restr_mem_maximalAtlas (contDiffGroupoid ω P) hc (cs z).localInverse.open_source

include rs hg

/-- No branch or branch-correctness premise remains in the derived original
metric coefficient. Both actual cover model laws still refer to the same pr. -/
theorem source_metric (hc : c∈IsManifold.maximalAtlas CC ω M)
    (p : Plane) (hp : p∈(realChart pr cs c z).target) (u v : Plane) :
    inner ℝ (mfderiv P P (realChart pr cs c z).symm p u)
      (mfderiv P P (realChart pr cs c z).symm p v)=
        ThinPartUniformizingCoefficient.coefficient (branch pr cs c z) p*(u.1*v.1+u.2*v.2) :=
  ThinPartUniformizingCoefficient.source_metric pr rs (realChart pr cs c z) (branch pr cs c z)
    (real_branch_differentiable pr cs c z hc) (real_branch_projection pr cs c z) hg p hp u v

theorem coefficient_positive (hc : c∈IsManifold.maximalAtlas CC ω M)
    (hr : ThinPartRealModel.chart c∈IsManifold.maximalAtlas P ω M)
    (p : Plane) (hp : p∈(realChart pr cs c z).target) :
    0<ThinPartUniformizingCoefficient.coefficient (branch pr cs c z) p :=
  ThinPartUniformizingCoefficient.coefficient_positive pr rs (realChart pr cs c z) (branch pr cs c z)
    (real_branch_differentiable pr cs c z hc) (real_branch_projection pr cs c z) hg
    (realChart_maximal pr cs c z hr) p hp

theorem coefficient_density (hc : c∈IsManifold.maximalAtlas CC ω M)
    (hr : ThinPartRealModel.chart c∈IsManifold.maximalAtlas P ω M)
    (p : Plane) (hp : p∈(realChart pr cs c z).target) :
    ThinPartSourceChartGram.density (realChart pr cs c z).symm p=
      ThinPartUniformizingCoefficient.coefficient (branch pr cs c z) p :=
  ThinPartUniformizingCoefficient.coefficient_density pr rs (realChart pr cs c z) (branch pr cs c z)
    (real_branch_differentiable pr cs c z hc) (real_branch_projection pr cs c z) hg
    (realChart_maximal pr cs c z hr) p hp

end OriginalMetric
section ActualSource
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [ChartedSpace ℂ M] [IsManifold CC ω M]
    [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun y : M => TangentSpace P y)] [CompactSpace M]
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → M) (e : Ambient Γ ≃ₜ M)
    (ep : ∀ z,e (ambientProjection Γ z)=pr z) (sm : IsLocalDiffeomorph CR P ω pr) (cs : IsLocalDiffeomorph CC CC ω pr)
    (hg : ∀ (z : ℍ) (u v : TangentSpace CR z),
      inner ℝ (mfderiv CR P pr z u) (mfderiv CR P pr z v)=
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e
include h ep sm hg

/-- Constructed actual local inverse branches supply the original Laplacian. -/
theorem source_laplacian :
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
      (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
      IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
    ∀ (c : OpenPartialHomeomorph M ℂ) (hc : c∈IsManifold.maximalAtlas CC ω M)
      (hr : ThinPartRealModel.chart c∈IsManifold.maximalAtlas P ω M) (z : ℍ)
      (g : M → ℝ),ContMDiff P 𝓘(ℝ,ℝ) ∞ g → ∀ p∈(realChart pr cs c z).target,
        ThinPartSourceSmooth.laplacian Γ h e g ((realChart pr cs c z).symm p)=
          ThinPartConformalLaplacian.flatLaplacian (g ∘ (realChart pr cs c z).symm) p/
            ThinPartUniformizingCoefficient.coefficient (branch pr cs c z) p := by
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
    (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
  intro c hc hr z g hs p hp
  exact ThinPartUniformizingCoefficient.source_laplacian Γ h pr e ep sm hg
    (realChart pr cs c z) (realChart_maximal pr cs c z hr) (branch pr cs c z)
    (real_branch_differentiable pr cs c z hc) (real_branch_projection pr cs c z) g hs p hp

/-- The actual local chart and branch are constructed. All three physical
integrands use their derived metric coefficient; no branch or integral law is supplied. -/
theorem source_budget_integrals :
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
      (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
      IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
    ∀ {ι : Type*} [Fintype ι] (c : OpenPartialHomeomorph M ℂ)
      (hc : c∈IsManifold.maximalAtlas CC ω M)
      (hr : ThinPartRealModel.chart c∈IsManifold.maximalAtlas P ω M) (z : ℍ),
      ∀ (g : ι → M → ℝ),(∀ i,ContMDiff P 𝓘(ℝ,ℝ) ∞ (g i)) → ∀ sigma : ℝ,
        let d:=realChart pr cs c z
        let H:=branch pr cs c z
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
  intro ι _ c hc hr z g hs sigma
  exact ThinPartUniformizingCoefficient.source_budget_integrals Γ h pr e ep sm hg
    (realChart pr cs c z) (realChart_maximal pr cs c z hr) (branch pr cs c z)
    (real_branch_differentiable pr cs c z hc) (real_branch_projection pr cs c z) g hs sigma
end ActualSource

/-- A genuine identity H-cover supplies actual complex branch data at every
positive-height source point; the library's selected inverse is not assumed to be id. -/
theorem identity_cover_model (z : ℍ) :
    branch (fun w : ℍ => w) (Diffeomorph.refl (I:=CC) (M:=ℍ) (n:=ω)).isLocalDiffeomorph
      (chartAt ℂ z) z ((chartAt ℂ z) z)=z :=
  branch_center _ _ _ _ (mem_chart_source ℂ z)

end Bolza.ThinPartLocalUniformizingBranch
