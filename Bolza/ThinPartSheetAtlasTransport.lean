/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartSheetMetricTransport

@[expose] public section
noncomputable section
namespace Bolza.ThinPartSheetAtlasTransport
open Set Topology Filter MeasureTheory Bundle
open scoped ContDiff Manifold UpperHalfPlane ENNReal Bundle
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
local notation "CR" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
open ThinPartUniformizingCoefficient

variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]

/-- Genuine inverse-chart equations identify the second chart's source exactly. -/
theorem source_image (c d : OpenPartialHomeomorph M Plane) (ht : c.target=d.target)
    (A : Diffeomorph P P M M ω) (he : ∀ p∈d.target,A (c.symm p)=d.symm p) :
    d.source=A '' c.source := by
  ext y
  constructor
  · intro hy
    refine ⟨c.symm (d y),c.map_target' (by rw [ht]; exact d.map_source' hy),?_⟩
    rw [he (d y) (d.map_source' hy),d.left_inv hy]
  · rintro ⟨x,hx,rfl⟩
    have hcx : c x∈d.target := by rw [←ht]; exact c.map_source' hx
    have hpoint := he (c x) hcx
    rw [c.left_inv hx] at hpoint
    rw [hpoint]
    exact d.map_target' hcx

/-- The actual forward coordinate expression follows from the inverse point law. -/
theorem forward_eq (c d : OpenPartialHomeomorph M Plane) (ht : c.target=d.target)
    (A : Diffeomorph P P M M ω) (he : ∀ p∈d.target,A (c.symm p)=d.symm p)
    (y : M) (hy : y∈d.source) : d y=c (A.symm y) := by
  have hpoint := he (d y) (d.map_source' hy)
  rw [d.left_inv hy] at hpoint
  have hi : A.symm y=c.symm (d y) := by
    calc
      A.symm y=A.symm (A (c.symm (d y))) := congrArg A.symm hpoint.symm
      _=c.symm (d y) := A.symm_apply_apply _
  rw [hi,c.right_inv (by rw [ht]; exact d.map_source' hy)]

/-- Atlas membership on one sheet and a genuine analytic source symmetry imply
atlas membership on the other sheet; no metric law is required. -/
theorem maximal (c d : OpenPartialHomeomorph M Plane)
    (hc : c∈IsManifold.maximalAtlas P ω M) (ht : c.target=d.target)
    (A : Diffeomorph P P M M ω) (he : ∀ p∈d.target,A (c.symm p)=d.symm p) :
    d∈IsManifold.maximalAtlas P ω M := by
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  constructor
  · intro y hy
    have hAc : A.symm y∈c.source := by
      obtain ⟨x,hx,hxy⟩ := (source_image c d ht A he ▸ hy)
      rw [←hxy,A.symm_apply_apply]
      exact hx
    have hgerm : d =ᶠ[𝓝 y] c ∘ A.symm := by
      filter_upwards [d.open_source.mem_nhds hy] with z hz
      exact forward_eq c d ht A he z hz
    exact (((contMDiffAt_of_mem_maximalAtlas hc hAc).comp y
      A.symm.contMDiff.contMDiffAt).congr_of_eventuallyEq hgerm).contMDiffWithinAt
  · intro p hp
    have hpc : p∈c.target := by rwa [ht]
    have hgerm : d.symm =ᶠ[𝓝 p] A ∘ c.symm := by
      filter_upwards [d.open_target.mem_nhds hp] with z hz
      exact (he z hz).symm
    exact ((A.contMDiff.contMDiffAt.comp p
      (contMDiffAt_symm_of_mem_maximalAtlas hc hpc)).congr_of_eventuallyEq hgerm).contMDiffWithinAt

/-- All sheet atlas memberships are derived from one actual reference chart. -/
theorem family_maximal {κ : Type*} (C : κ → OpenPartialHomeomorph M Plane)
    (T : Set Plane) (ht : ∀ j,(C j).target=T) (j0 : κ)
    (hc : C j0∈IsManifold.maximalAtlas P ω M) (A : κ → Diffeomorph P P M M ω)
    (he : ∀ j p,p∈T → A j ((C j0).symm p)=(C j).symm p) :
    ∀ j,C j∈IsManifold.maximalAtlas P ω M := by
  intro j
  exact maximal (C j0) (C j) hc ((ht j0).trans (ht j).symm) (A j)
    (fun p hp => he j p (by rwa [ht j] at hp))


section Budgets
variable [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun y : M => TangentSpace P y)] [CompactSpace M]
    (pr : ℍ → M) (sm : IsLocalDiffeomorph CR P ω pr)
    (hg : ∀ (z : ℍ) (u v : TangentSpace CR z),
      inner ℝ (mfderiv CR P pr z u) (mfderiv CR P pr z v)=
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
    (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (e : Ambient Γ ≃ₜ M)
    (ep : ∀ z,e (ambientProjection Γ z)=pr z)
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e

/-- Genuine sheet symmetries derive all other atlas memberships and metric
coefficients from one actual reference chart and one commuting branch. -/
theorem branch_sheet_budgets :
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
      (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
      IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
    ∀ {κ ι : Type*} [Fintype κ] [Fintype ι] (C : κ → OpenPartialHomeomorph M Plane)
      (j0 : κ) (hc0 : C j0∈IsManifold.maximalAtlas P ω M) (T : Set Plane)
      (ht : ∀ j,(C j).target=T) (pi : M → Plane)
      (hp : ∀ j y,y∈(C j).source → pi y=C j y)
      (hcov : ∀ y,pi y∈T → ∃ j,y∈(C j).source)
      (hsheets : Pairwise (fun i j => Disjoint (C i).source (C j).source))
      (A : κ → Diffeomorph P P M M ω)
      (hA : ∀ j y (u v : TangentSpace P y),
        inner ℝ (mfderiv P P (A j) y u) (mfderiv P P (A j) y v)=inner ℝ u v)
      (he : ∀ j p,p∈T → A j ((C j0).symm p)=(C j).symm p) (H : ℂ → ℍ),
      (∀ p∈(C j0).target,DifferentiableAt ℂ (ambient H) (Complex.equivRealProdCLM.symm p)) →
      (∀ p∈(C j0).target,pr (planeLift H p)=(C j0).symm p) →
      ∀ (g : ι → M → ℝ),(∀ i,ContMDiff P IR ∞ (g i)) →
      (∀ j i y,g i (A j y)=g i y) → ∀ sigma : ℝ,
      (∫ y in pi ⁻¹' T,ThinPartChamberBudgets.massDensity g y ∂μ)=
        (Fintype.card κ : ℝ)*(∑ i,∫ p in T,coefficient H p*(g i ((C j0).symm p))^2) ∧
      (∫ y in pi ⁻¹' T,ThinPartChamberBudgets.energyDensity Γ h e g y ∂μ)=
        (Fintype.card κ : ℝ)*(∑ i,∫ p in T,
          (fderiv ℝ (g i ∘ (C j0).symm) p (1,0))^2+(fderiv ℝ (g i ∘ (C j0).symm) p (0,1))^2) ∧
      (∫ y in pi ⁻¹' T,ThinPartChamberBudgets.residualDensity Γ h e g sigma y ∂μ)=
        (Fintype.card κ : ℝ)*(∑ i,∫ p in T,coefficient H p*
          (ThinPartConformalLaplacian.flatLaplacian (g i ∘ (C j0).symm) p/coefficient H p-
            sigma*g i ((C j0).symm p))^2) := by
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
    (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
  intro κ ι _ _ C j0 hc0 T ht pi hp hcov hsheets A hA he H hH hHproj g hs heven sigma
  exact ThinPartSheetMetricTransport.branch_sheet_budgets pr sm hg Γ h e ep C
    (family_maximal C T ht j0 hc0 A he) T ht pi hp hcov hsheets j0 A hA he H hH hHproj g hs heven sigma
end Budgets

/-- An actual nonidentity hyperbolic Fermi motion gives a chart admitted by
transport from the genuine identity chart. -/
theorem nonidentity_atlas_model :
    ∃ (A : Diffeomorph P P Plane Plane ω) (d : OpenPartialHomeomorph Plane Plane),
      (∃ p,A p≠p) ∧ d.target=Set.univ ∧ (∀ p,d.symm p=A p) ∧
        d∈IsManifold.maximalAtlas P ω Plane := by
  letI : RiemannianBundle (fun y : Plane => TangentSpace P y) := ThinPartFermiCurvature.bundle
  obtain ⟨A,d,hne,ht,he,_⟩ := ThinPartSheetMetricTransport.nonidentity_chart_model
  let c := (Homeomorph.refl Plane).toOpenPartialHomeomorph
  have hc : c∈IsManifold.maximalAtlas P ω Plane := by
    rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
    exact ⟨contMDiff_id.contMDiffOn,contMDiff_id.contMDiffOn⟩
  refine ⟨A,d,hne,ht,he,?_⟩
  exact maximal c d hc ht.symm A (fun p _ => (he p).symm)

end Bolza.ThinPartSheetAtlasTransport
