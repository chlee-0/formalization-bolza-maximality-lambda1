/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartStereographicWalls

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartStereographicVolume
open Set Topology MeasureTheory Bundle
open scoped UpperHalfPlane ContDiff Manifold ENNReal Bundle
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartCoordinateChambers
open ThinPartStereographicWalls
local notation "P" => 𝓘(ℝ,Plane)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun y : M => TangentSpace P y)]
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → M) (e : Ambient Γ ≃ₜ M)
    (ep : ∀ z,e (ambientProjection Γ z)=pr z) (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr)
    (hg : ∀ (z : ℍ) (u v : TangentSpace 𝓘(ℝ,ℂ) z),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) P pr z u) (mfderiv 𝓘(ℝ,ℂ) P pr z v)=
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e
include h ep sm hg

/-- Actual chart Gram density preserves Euclidean nullity. The metric/atlas chart
measure equality is derived from the supplied geometric cover, not postulated. -/
theorem chart_null (c : OpenPartialHomeomorph M Plane)
    (hc : c∈IsManifold.maximalAtlas P ω M) (s : Set M) (hs : MeasurableSet s)
    (hn : (volume : Measure Plane) (c.target ∩ c.symm ⁻¹' s)=0) : μ (s∩c.source)=0 := by
  have he := congrArg (fun ν : Measure M => ν s)
    (ThinPartSourceAtlasVolume.chartMeasure_eq_restrict Γ h pr e ep sm hg c hc)
  rw [Measure.restrict_apply hs] at he
  rw [← he,ThinPartSourceAtlasVolume.chartMeasure,Measure.map_apply_of_aemeasurable
    (ThinPartSourceAtlasVolume.inverse_aemeasurable Γ h pr e ep sm hg c c.target
      c.open_target.measurableSet (subset_refl _)) hs,
    Measure.restrict_apply' c.open_target.measurableSet,inter_comm]
  exact withDensity_absolutelyContinuous volume _ hn

/-- A single physical source point is null by its genuine original chart. -/
theorem singleton_null [T1Space M] (y : M) : μ {y}=0 := by
  let c := chartAt Plane y
  have hn : (volume : Measure Plane) (c.target ∩ c.symm ⁻¹' {y})=0 := by
    have hp0 : (volume : Measure Plane) {c y}=0 := by
      change ((volume : Measure ℝ).prod (volume : Measure ℝ)) {c y}=0
      exact measure_singleton (c y)
    apply measure_mono_null _ hp0
    intro p hp
    have he : c.symm p=y := hp.2
    change p=c y
    rw [← he,c.right_inv hp.1]
  have H := chart_null Γ h pr e ep sm hg c (IsManifold.chart_mem_maximalAtlas y)
    {y} (measurableSet_singleton y) hn
  have he : {y}∩c.source={y} := Set.inter_eq_left.mpr (by
    intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact mem_chart_source Plane y)
  rwa [he] at H

theorem countable_null [T1Space M] (E : Set M) (hE : E.Countable) : μ E=0 := by
  letI : NullSingletonClass μ := ⟨singleton_null Γ h pr e ep sm hg⟩
  exact hE.measure_zero μ

/-- Countable exceptional points, including ramification and infinity, do not require
a false global unramified coordinate chart. -/
theorem null_of_chart_cover [T1Space M] {K : Type*} [Countable K]
    (C : K → OpenPartialHomeomorph M Plane) (hC : ∀ k,C k∈IsManifold.maximalAtlas P ω M)
    (E : Set M) (hE : E.Countable) (hcov : ∀ y,y∈E ∨ ∃ k,y∈(C k).source)
    (s : Set M) (hs : MeasurableSet s)
    (hn : ∀ k,(volume : Measure Plane) ((C k).target ∩ (C k).symm ⁻¹' s)=0) : μ s=0 := by
  apply measure_mono_null (t := E ∪ ⋃ k,s∩(C k).source)
  · intro y hy
    rcases hcov y with he | ⟨k,hk⟩
    · exact Or.inl he
    · exact Or.inr (mem_iUnion.mpr ⟨k,hy,hk⟩)
  · exact measure_union_null (countable_null Γ h pr e ep sm hg E hE)
      (measure_iUnion_null (fun k => chart_null Γ h pr e ep sm hg (C k) (hC k) s hs (hn k)))

/-- In a genuine branch-coordinate chart, the actual metric volume of every nonzero
stereographic linear wall is zero. No local density law is assumed. -/
theorem chart_linear_wall_null (c : OpenPartialHomeomorph M Plane)
    (hc : c∈IsManifold.maximalAtlas P ω M) (J : M → V) (hJ : Measurable J)
    (hcoord : ∀ p∈c.target,J (c.symm p)=stereo (Complex.measurableEquivRealProd.symm p))
    (a b d : ℝ) (habd : a≠0 ∨ b≠0 ∨ d≠0) :
    μ ({y | a*J y 0+b*J y 1+d*J y 2=0}∩c.source)=0 := by
  apply chart_null Γ h pr e ep sm hg c hc _
    (by measurability)
  have hm := (Complex.volume_preserving_equiv_real_prod.symm
    Complex.measurableEquivRealProd).measure_preimage_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding
      {z | a*stereo z 0+b*stereo z 1+d*stereo z 2=0}
  rw [linear_wall_null a b d habd] at hm
  apply measure_mono_null _ hm
  intro p hp
  change a*stereo (Complex.measurableEquivRealProd.symm p) 0+
    b*stereo (Complex.measurableEquivRealProd.symm p) 1+
    d*stereo (Complex.measurableEquivRealProd.symm p) 2=0
  rw [← hcoord p hp.1]
  exact hp.2

/-- The exact original-chart coordinate identities and a countable exceptional set
derive physical wall nullity. They do not assume any measure/area correctness law. -/
theorem source_linear_wall_null [T1Space M] {K : Type*} [Countable K]
    (C : K → OpenPartialHomeomorph M Plane) (hC : ∀ k,C k∈IsManifold.maximalAtlas P ω M)
    (E : Set M) (hE : E.Countable) (hcov : ∀ y,y∈E ∨ ∃ k,y∈(C k).source)
    (J : M → V) (hJ : Measurable J)
    (hcoord : ∀ k p,p∈(C k).target → J ((C k).symm p)=stereo (Complex.measurableEquivRealProd.symm p))
    (a b d : ℝ) (habd : a≠0 ∨ b≠0 ∨ d≠0) : μ {y | a*J y 0+b*J y 1+d*J y 2=0}=0 := by
  apply measure_mono_null (t := E ∪ ⋃ k, {y | a*J y 0+b*J y 1+d*J y 2=0}∩(C k).source)
  · intro y hy
    rcases hcov y with he | ⟨k,hk⟩
    · exact Or.inl he
    · exact Or.inr (mem_iUnion.mpr ⟨k,hy,hk⟩)
  · exact measure_union_null (countable_null Γ h pr e ep sm hg E hE)
      (measure_iUnion_null (fun k => chart_linear_wall_null Γ h pr e ep sm hg (C k) (hC k)
        J hJ (hcoord k) a b d habd))

section BranchCoordinates
variable [T1Space M] {K : Type*} [Countable K]
    (C : K → OpenPartialHomeomorph M Plane) (hC : ∀ k,C k∈IsManifold.maximalAtlas P ω M)
    (E : Set M) (hE : E.Countable) (hcov : ∀ y,y∈E ∨ ∃ k,y∈(C k).source)
    (J : M → V) (hJ : Measurable J)
    (hcoord : ∀ k p,p∈(C k).target → J ((C k).symm p)=stereo (Complex.measurableEquivRealProd.symm p))

include C hC E hE hcov hJ hcoord

/-- All explicit physical coordinate walls are now proved null from genuine charts. -/
theorem source_walls_null :
    (∀ i : Fin 3,μ {y | J y i=0}=0) ∧
    (∀ i j : Fin 3,i≠j → μ {y | J y i=J y j}=0) ∧
    (∀ i j : Fin 3,i≠j → μ {y | J y i= -J y j}=0) := by
  have hl := source_linear_wall_null Γ h pr e ep sm hg C hC E hE hcov J hJ hcoord
  refine ⟨coordinate_zero_null μ J hl,?_,?_⟩
  · intro i j hij
    simpa using coordinate_signed_null μ J hl i j hij 1
  · intro i j hij
    simpa using coordinate_signed_null μ J hl i j hij (-1)

/-- A.e. chamber coverage holds for the independently defined original atlas volume. -/
theorem intrinsic_regular_ae :
    ∀ᵐ y ∂(ThinPartSourceAtlasVolume.atlasVolume (M := M)),J y∈regular := by
  rw [ThinPartSourceAtlasVolume.atlasVolume_eq Γ h pr e ep sm hg]
  have hw := source_walls_null Γ h pr e ep sm hg C hC E hE hcov J hJ hcoord
  exact regular_pull_ae μ J hw.1 hw.2.1 hw.2.2

variable [CompactSpace M]
    [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)]

/-- The physical48-budget endpoint assumes explicit original branch-coordinate and
metric/trial laws. It assumes no wall nullity, tiling, volume or integral compatibility. -/
theorem source_budget_factors
    (D : Label → Diffeomorph P P M M ω)
    (hD : ∀ g y (u v : TangentSpace P y),inner ℝ (mfderiv P P (D g) y u) (mfderiv P P (D g) y v)=inner ℝ u v)
    (hperm : ∀ g y,J (D g y)=motion g (J y))
    (phi : Fin 3 → M → ℝ) (hs : ∀ i,ContMDiff P 𝓘(ℝ,ℝ) ∞ (phi i))
    (he : ∀ g i y,phi i (D g y)=sign (g.2 i)*phi (g.1 i) y) (sigma : ℝ) :
    ThinPartSourceSmooth.trialMass Γ h e Finset.univ phi=48*(∫ y in sourceChamber J,ThinPartChamberBudgets.massDensity phi y ∂μ) ∧
    ThinPartSourceSmooth.trialEnergy Γ h e Finset.univ phi=48*(∫ y in sourceChamber J,ThinPartChamberBudgets.energyDensity Γ h e phi y ∂μ) ∧
    ThinPartSourceSmooth.trialResidual Γ h e Finset.univ phi sigma=48*(∫ y in sourceChamber J,ThinPartChamberBudgets.residualDensity Γ h e phi sigma y ∂μ) := by
  have hw := source_walls_null Γ h pr e ep sm hg C hC E hE hcov J hJ hcoord
  exact ThinPartCoordinateChambers.source_budget_factors Γ h pr e ep sm hg J hJ D hD hperm
    hw.1 hw.2.1 hw.2.2 phi hs he sigma
end BranchCoordinates

end Bolza.ThinPartStereographicVolume
