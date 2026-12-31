/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartPromotedSheets

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.ThinPartHolomorphicSheets
open Set Topology Filter MeasureTheory Bundle
open scoped ContDiff Manifold UpperHalfPlane ENNReal Bundle
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
open ThinPartChamberSheets ThinPartUniformizingCoefficient
local notation "P" => 𝓘(ℝ,Plane)
local notation "CR" => 𝓘(ℝ,ℂ)
local notation "CC" => 𝓘(ℂ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "D" => ThinPartChamberTopology.domain
local notation "T" => ThinPartRealModel.coordinates '' D

section Topological
variable {M : Type*} [TopologicalSpace M]

def complexCharts (j : Affine → M) (hj : IsOpenEmbedding j) (i : Fin 2) :
    OpenPartialHomeomorph M ℂ := (chart (i==1)).lift_openEmbedding hj

theorem complexCharts_target (j : Affine → M) (hj : IsOpenEmbedding j) (i : Fin 2) :
    (complexCharts j hj i).target=D := rfl

/-- The inverse point maps agree exactly, including their real model conversion.
No equality of arbitrary forward extensions outside the chart sources is used. -/
theorem inverse_coordinates (j : Affine → M) (hj : IsOpenEmbedding j) (i : Fin 2) (p : Plane) :
    (complexCharts j hj i).symm (ThinPartRealModel.coordinates.symm p)=
      (ThinPartPromotedSheets.charts j hj i).symm p := rfl

/-- The actual quotient projection square derives covering, not just surjectivity. -/
theorem source_covering (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (pr : ℍ → M) (e : Ambient Γ ≃ₜ M) (ep : ∀ z,e (ambientProjection Γ z)=pr z) :
    IsCoveringMap pr := by
  have he : pr=e ∘ ambientProjection Γ := funext (fun z => (ep z).symm)
  rw [he]
  exact (projection_covering Γ h).homeomorph_comp e
/-- The same actual quotient square derives surjectivity without manifold inputs. -/
theorem source_surjective (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (pr : ℍ → M)
    (e : Ambient Γ ≃ₜ M) (ep : ∀ z,e (ambientProjection Γ z)=pr z) : Function.Surjective pr := by
  intro y
  obtain ⟨q,rfl⟩ := e.surjective y
  exact ⟨q.out,(ep q.out).symm.trans (congrArg e (Quotient.out_eq q))⟩
end Topological

section Complex
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace ℂ M] [IsManifold CC ω M]
    (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → M) (e : Ambient Γ ≃ₜ M)
    (ep : ∀ z,e (ambientProjection Γ z)=pr z) (cs : IsLocalDiffeomorph CC CC ω pr)

include h ep cs in
/-- Actual reference chart membership and the same complex covering construct a
whole chamber branch; no branch, basepoint lift or topology premise is supplied. -/
theorem exists_reference_branch (j : Affine → M) (hj : IsOpenEmbedding j)
    (hc : complexCharts j hj 0∈IsManifold.maximalAtlas CC ω M) :
    ∃ H : ℂ → ℍ,Set.InjOn H D ∧
      (∀ w∈D,ContMDiffAt CC CC ω H w) ∧
      (∀ p∈T,DifferentiableAt ℂ (ambient H) (ThinPartRealModel.coordinates.symm p)) ∧
      (∀ p∈T,pr (planeLift H p)=(ThinPartPromotedSheets.charts j hj 0).symm p) := by
  let c := complexCharts j hj 0
  let w0 : c.target := ⟨⟨1/4,1/8⟩,ThinPartChamberTopology.interior_model⟩
  obtain ⟨z,hz⟩ := source_surjective Γ pr e ep (c.symm w0)
  obtain ⟨H,_,hinj,hH⟩ := ThinPartChamberTopology.exists_chamber_branch pr
    (source_covering Γ h pr e ep) cs c hc rfl w0 z hz
  have hzD (p : Plane) (hp : p∈T) : ThinPartRealModel.coordinates.symm p∈D := by
    obtain ⟨z,hz,rfl⟩ := hp
    simpa using hz
  refine ⟨H,hinj,(fun w hw => (hH w hw).2),?_,?_⟩
  · intro p hp
    have hh := (UpperHalfPlane.contMDiff_coe (H (ThinPartRealModel.coordinates.symm p))).comp _
      (hH _ (hzD p hp)).2
    exact (contMDiffAt_iff_contDiffAt.mp hh).differentiableAt (by simp)
  · intro p hp
    exact (hH _ (hzD p hp)).1.trans (inverse_coordinates j hj 0 p)
end Complex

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
/-- A genuine holomorphic source swap derives its real metric symmetry and a
whole branch is constructed. Both original atlas memberships stay explicit. -/
theorem branch_sheet_budgets :
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
      (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
      IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
    ∀ {ι : Type*} [Fintype ι] (j : Affine → M) (hj : IsOpenEmbedding j)
      (hc : complexCharts j hj 0∈IsManifold.maximalAtlas CC ω M)
      (hrc : ThinPartPromotedSheets.charts j hj 0∈IsManifold.maximalAtlas P ω M)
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
  intro ι _ j hj hc hrc pi hp hr F hf g hs heven sigma
  let cov := source_covering Γ h pr e ep
  let surj := ThinPartCurvatureIntegral.source_surjective Γ pr e ep
  let A := ThinPartHolomorphicSource.realDiffeomorph pr cov surj cs sm F
  obtain ⟨H,hi,hH,hd,hl⟩ := exists_reference_branch Γ h pr e ep cs j hj hc
  refine ⟨H,hi,hH,hl,?_⟩
  exact ThinPartPromotedSheets.branch_sheet_budgets pr sm hg Γ h e ep j hj hrc pi hp hr A
    (ThinPartHolomorphicSource.metric pr cov surj cs sm F hg) hf H
    (fun p hp => hd p (by rwa [ThinPartPromotedSheets.charts_target] at hp))
    (fun p hp => hl p (by rwa [ThinPartPromotedSheets.charts_target] at hp)) g hs heven sigma
end Budgets

/-- The existing actual nonidentity holomorphic native map remains nonidentity
when its point map is viewed through the derived real source diffeomorphism. -/
theorem nonidentity_model :
    letI := ThinPartRealModel.chartedSpace ℍ
    ∃ F : Diffeomorph CC CC ℍ ℍ ω,
      ∃ A : Diffeomorph P P ℍ ℍ ω,(∀ z,A z=F z) ∧ A UpperHalfPlane.I≠UpperHalfPlane.I := by
  obtain ⟨F,_,hne⟩ := ThinPartCayleySchwarz.nonidentity_model
  letI := ThinPartRealModel.chartedSpace ℍ
  letI : IsManifold P ω ℍ := ThinPartRealModel.analytic_manifold
  let rs : IsLocalDiffeomorph CR P ω (fun z : ℍ => z) :=
    (ThinPartRealModel.modelEquiv (M := ℍ)).symm.isLocalDiffeomorph
  let A := ThinPartHolomorphicSource.realDiffeomorph (fun z : ℍ => z)
    ThinPartWholeUniformizingBranch.identity_covering Function.surjective_id
    (Diffeomorph.refl CC ℍ ω).isLocalDiffeomorph rs F
  exact ⟨F,A,(fun _ => rfl),hne⟩

end Bolza.ThinPartHolomorphicSheets
