/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartHolomorphicSheets

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.ThinPartCoverAtlasCompatibility
open Set Topology Filter MeasureTheory Bundle
open scoped ContDiff Manifold UpperHalfPlane ENNReal Bundle
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
open ThinPartChamberSheets ThinPartUniformizingCoefficient
local notation "P" => 𝓘(ℝ,Plane)
local notation "CR" => 𝓘(ℝ,ℂ)
local notation "CC" => 𝓘(ℂ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "E" => ThinPartRealModel.coordinates
local notation "D" => ThinPartChamberTopology.domain
local notation "T" => E '' D

/-- Restrict actual complex chart expressions to real scalars, without changing
any points or the installed complex-coordinate charted spaces. -/
theorem complex_to_real_at {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace ℂ X] [ChartedSpace ℂ Y] (f : X → Y) (x : X)
    (hf : ContMDiffAt CC CC ω f x) : ContMDiffAt CR CR ω f x := by
  rw [contMDiffAt_iff] at hf ⊢
  simp only [extChartAt_coe,extChartAt_coe_symm,modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm,Function.comp_id,Function.id_comp] at hf ⊢
  exact ⟨hf.1,hf.2.restrict_scalars ℝ⟩

section Identity
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [ChartedSpace ℂ M] [IsManifold CC ω M]
    (pr : ℍ → M) (cs : IsLocalDiffeomorph CC CC ω pr)
    (rs : IsLocalDiffeomorph CR P ω pr) (surj : Function.Surjective pr)

include cs rs surj in
/-- The same actual cover derives analyticity of identity from the installed
real plane atlas to the original complex-coordinate real atlas. -/
theorem identity_to_complex : ContMDiff P CR ω (fun y : M => y) := by
  intro y
  obtain ⟨z,rfl⟩ := surj y
  have hh := (complex_to_real_at pr _ (cs.contMDiff _)).comp (pr z)
    (rs z).contMDiffAt_localInverse
  have he : (fun y : M => y) =ᶠ[𝓝 (pr z)] pr ∘ (rs z).localInverse :=
    (rs z).localInverse_eventuallyEq_right.symm
  exact hh.congr_of_eventuallyEq he

include cs rs surj in
/-- The reverse identity uses the actual complex cover inverse and the original
real cover. No relation between atlas definitions is assumed. -/
theorem identity_to_real : ContMDiff CR P ω (fun y : M => y) := by
  intro y
  obtain ⟨z,rfl⟩ := surj y
  have hi := complex_to_real_at (cs z).localInverse (pr z) (cs z).contMDiffAt_localInverse
  have hh := (rs.contMDiff _).comp (pr z) hi
  have he : (fun y : M => y) =ᶠ[𝓝 (pr z)] pr ∘ (cs z).localInverse :=
    (cs z).localInverse_eventuallyEq_right.symm
  exact hh.congr_of_eventuallyEq he

/-- Actual analytic identity between the two installed source atlas models. -/
def identityDiffeomorph : Diffeomorph P CR M M ω where
  toEquiv := Equiv.refl M
  contMDiff_toFun := identity_to_complex pr cs rs surj
  contMDiff_invFun := identity_to_real pr cs rs surj

include cs rs surj in
/-- Every actual original complex maximal chart, converted to plane coordinates,
belongs to the installed original real maximal atlas. -/
theorem real_chart_maximal (c : OpenPartialHomeomorph M ℂ)
    (hc : c∈IsManifold.maximalAtlas CC ω M) :
    ThinPartRealModel.chart c∈IsManifold.maximalAtlas P ω M := by
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  constructor
  · intro y hy
    have hcy : y∈c.source := by rwa [ThinPartRealModel.chart_source] at hy
    have h1 := complex_to_real_at c y (contMDiffAt_of_mem_maximalAtlas hc hcy)
    have h2 := h1.comp y (identity_to_complex pr cs rs surj y)
    have h3 := (E).contDiff.contMDiff.contMDiffAt.comp y h2
    exact h3.contMDiffWithinAt
  · intro p hp
    have hcp : (E).symm p∈c.target := by
      rw [ThinPartRealModel.chart_target] at hp
      obtain ⟨w,hw,rfl⟩ := hp
      simpa using hw
    have h1 := complex_to_real_at c.symm ((E).symm p) (contMDiffAt_symm_of_mem_maximalAtlas hc hcp)
    have h2 := h1.comp p (E).symm.contDiff.contMDiff.contMDiffAt
    have h3 := (identity_to_real pr cs rs surj (c.symm ((E).symm p))).comp p h2
    exact h3.contMDiffWithinAt
end Identity

section Promotion
variable {M : Type*} [TopologicalSpace M] (j : Affine → M) (hj : IsOpenEmbedding j)

/-- Equality on the actual source is sufficient; arbitrary forward extensions
outside the affine embedding are not identified. -/
theorem promoted_eqOnSource (i : Fin 2) :
    (ThinPartPromotedSheets.charts j hj i).EqOnSource
      (ThinPartRealModel.chart (ThinPartHolomorphicSheets.complexCharts j hj i)) := by
  constructor
  · rw [ThinPartPromotedSheets.charts_source,ThinPartRealModel.chart_source,
      ThinPartChamberSheets.real_sheet_source]
    rfl
  · rintro y ⟨p,_,rfl⟩
    rw [ThinPartPromotedSheets.charts_coordinate]
    change E p.val.1=E (ThinPartHolomorphicSheets.complexCharts j hj i (j p))
    change E p.val.1=E ((chart (i==1)).lift_openEmbedding hj (j p))
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
    rfl
end Promotion

section Original
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [ChartedSpace ℂ M] [IsManifold CC ω M]
    (pr : ℍ → M) (cs : IsLocalDiffeomorph CC CC ω pr)
    (rs : IsLocalDiffeomorph CR P ω pr) (surj : Function.Surjective pr)
include cs rs surj in
/-- The literal promoted real chart is admitted by the original installed atlas,
using the proved equality on its source and the same-cover identity. -/
theorem promoted_maximal (j : Affine → M) (hj : IsOpenEmbedding j) (i : Fin 2)
    (hc : ThinPartHolomorphicSheets.complexCharts j hj i∈IsManifold.maximalAtlas CC ω M) :
    ThinPartPromotedSheets.charts j hj i∈IsManifold.maximalAtlas P ω M :=
  (contDiffGroupoid ω P).mem_maximalAtlas_of_eqOnSource (promoted_eqOnSource j hj i)
    (real_chart_maximal pr cs rs surj _ hc)
end Original

section Budgets
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [ChartedSpace ℂ M] [IsManifold CC ω M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun y : M => TangentSpace P y)] [CompactSpace M]
    (pr : ℍ → M) (sm : IsLocalDiffeomorph CR P ω pr)
    (cs : IsLocalDiffeomorph CC CC ω pr)
    (hg : ∀ (z : ℍ) (u v : TangentSpace CR z),
      inner ℝ (mfderiv CR P pr z u) (mfderiv CR P pr z v)=
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
    (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (e : Ambient Γ ≃ₜ M)
    (ep : ∀ z,e (ambientProjection Γ z)=pr z)
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e

include cs in
/-- The same-cover atlas identity derives the real reference admission. Only
actual complex reference chart membership is supplied in the original budget endpoint. -/
theorem branch_sheet_budgets :
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
      (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
      IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
    ∀ {ι : Type*} [Fintype ι] (j : Affine → M) (hj : IsOpenEmbedding j)
      (hc : ThinPartHolomorphicSheets.complexCharts j hj 0∈IsManifold.maximalAtlas CC ω M)
      (pi : M → Plane) (hp : ∀ p : Affine,pi (j p)=ThinPartRealModel.coordinates p.val.1)
      (hr : pi ⁻¹' T⊆range j) (F : Diffeomorph CC CC M M ω)
      (hf : ∀ p : Affine,F (j p)=j (ThinPartPromotedSheets.flip p))
      (g : ι → M → ℝ),(∀ i,ContMDiff P IR ∞ (g i)) →
      (∀ i y,g i (F y)=g i y) → ∀ sigma : ℝ,
      ∃ H : ℂ → ℍ,Set.InjOn H D ∧ (∀ w∈D,ContMDiffAt CC CC ω H w) ∧
      (∀ p∈T,pr (planeLift H p)=(ThinPartPromotedSheets.charts j hj 0).symm p) ∧
      (∫ y in pi ⁻¹' T,ThinPartChamberBudgets.massDensity g y ∂μ)=
        2*(∑ i,∫ p in T,coefficient H p*(g i ((ThinPartPromotedSheets.charts j hj 0).symm p))^2) ∧
      (∫ y in pi ⁻¹' T,ThinPartChamberBudgets.energyDensity Γ h e g y ∂μ)=
        2*(∑ i,∫ p in T,
          (fderiv ℝ (g i ∘ (ThinPartPromotedSheets.charts j hj 0).symm) p (1,0))^2+
          (fderiv ℝ (g i ∘ (ThinPartPromotedSheets.charts j hj 0).symm) p (0,1))^2) ∧
      (∫ y in pi ⁻¹' T,ThinPartChamberBudgets.residualDensity Γ h e g sigma y ∂μ)=
        2*(∑ i,∫ p in T,coefficient H p*
          (ThinPartConformalLaplacian.flatLaplacian (g i ∘ (ThinPartPromotedSheets.charts j hj 0).symm) p/
            coefficient H p-sigma*g i ((ThinPartPromotedSheets.charts j hj 0).symm p))^2) := by
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
    (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
  intro ι _ j hj hc pi hp hr F hf g hs heven sigma
  have hrc := promoted_maximal pr cs sm
    (ThinPartHolomorphicSheets.source_surjective Γ pr e ep) j hj 0 hc
  exact ThinPartHolomorphicSheets.branch_sheet_budgets pr sm cs hg Γ h e ep
    j hj hc hrc pi hp hr F hf g hs heven sigma
end Budgets

/-- A genuine native upper-half-plane chart is admitted in its actual converted
real atlas and takes distinct values at heights1 and2. -/
theorem native_chart_model :
    letI := ThinPartRealModel.chartedSpace ℍ
    let c:=ThinPartRealModel.chart (chartAt ℂ UpperHalfPlane.I)
    c∈IsManifold.maximalAtlas P ω ℍ ∧
      c UpperHalfPlane.I=(0,1) ∧ c ThinPartIsometryAnalytic.highAnchor=(0,2) := by
  letI := ThinPartRealModel.chartedSpace ℍ
  letI : IsManifold P ω ℍ := ThinPartRealModel.analytic_manifold
  let rs : IsLocalDiffeomorph CR P ω (fun z : ℍ => z) :=
    (ThinPartRealModel.modelEquiv (M := ℍ)).symm.isLocalDiffeomorph
  refine ⟨real_chart_maximal (fun z : ℍ => z) (Diffeomorph.refl CC ℍ ω).isLocalDiffeomorph
    rs Function.surjective_id _ (IsManifold.subset_maximalAtlas (chart_mem_atlas ℂ UpperHalfPlane.I)),?_,?_⟩
  · rfl
  · rfl

end Bolza.ThinPartCoverAtlasCompatibility
