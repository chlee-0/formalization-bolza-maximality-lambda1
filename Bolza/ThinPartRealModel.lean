/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartFormMinMax

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartRealModel
open Set Topology
open scoped ContDiff Manifold
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "C" => 𝓘(ℝ,ℂ)

def coordinates : ℂ ≃L[ℝ] ThinPartFermi.Plane := Complex.equivRealProdCLM

def chart {M : Type*} [TopologicalSpace M] (e : OpenPartialHomeomorph M ℂ) :
    OpenPartialHomeomorph M ThinPartFermi.Plane := e.trans coordinates.toHomeomorph.toOpenPartialHomeomorph

theorem chart_source {M : Type*} [TopologicalSpace M] (e : OpenPartialHomeomorph M ℂ) :
    (chart e).source=e.source := by simp [chart]

theorem chart_target {M : Type*} [TopologicalSpace M] (e : OpenPartialHomeomorph M ℂ) :
    (chart e).target=coordinates '' e.target := by
  simp only [chart,OpenPartialHomeomorph.trans_target,Homeomorph.toOpenPartialHomeomorph_target,
    Set.preimage_univ,Set.inter_univ,Set.univ_inter]
  exact (coordinates.toEquiv.image_eq_preimage_symm e.target).symm

@[instance_reducible]
def chartedSpace (M : Type*) [TopologicalSpace M] [ChartedSpace ℂ M] : ChartedSpace ThinPartFermi.Plane M where
  atlas := chart '' atlas ℂ M
  chartAt x := chart (chartAt ℂ x)
  mem_chart_source x := by rw [chart_source]; exact mem_chart_source ℂ x
  chart_mem_atlas x := ⟨chartAt ℂ x,chart_mem_atlas ℂ x,rfl⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

theorem transition (e e' : OpenPartialHomeomorph M ℂ) :
    ((chart e).symm.trans (chart e')) =
      (coordinates.symm.toHomeomorph.toOpenPartialHomeomorph.trans (e.symm.trans e')).trans
        coordinates.toHomeomorph.toOpenPartialHomeomorph := by
  simp only [chart,OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,OpenPartialHomeomorph.trans_assoc]
  rfl

theorem transition_source (e e' : OpenPartialHomeomorph M ℂ) :
    ((chart e).symm.trans (chart e')).source=coordinates.symm ⁻¹' (e.symm.trans e').source := by
  ext p
  simp [chart,OpenPartialHomeomorph.trans_source]

/-- The actual model-coordinate change preserves real analytic atlas regularity. -/
theorem analytic_manifold [IsManifold C ω M] :
    letI := chartedSpace M
    IsManifold P ω M := by
  letI := chartedSpace M
  apply isManifold_of_contDiffOn
  rintro f f' ⟨e,he,rfl⟩ ⟨e',he',rfl⟩
  have ht : ContDiffOn ℝ ω (e.symm.trans e') (e.symm.trans e').source := by
    have hh := (StructureGroupoid.compatible (contDiffGroupoid ω C) he he').1
    change ContDiffOn ℝ ω (C ∘ (e.symm.trans e') ∘ (C).symm)
      ((C).symm ⁻¹' (e.symm.trans e').source ∩ range C) at hh
    simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.comp_id,
      Function.id_comp,Set.preimage_id_eq,Set.range_id,Set.inter_univ,id_eq] using hh
  simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.comp_id,
    Function.id_comp,Set.preimage_id_eq,Set.range_id,Set.inter_univ,id_eq]
  rw [transition_source]
  have hi : ContDiffOn ℝ ω coordinates.symm
      (coordinates.symm ⁻¹' (e.symm.trans e').source) := coordinates.symm.contDiff.contDiffOn
  have hh := coordinates.contDiff.comp_contDiffOn (ht.comp hi (fun p hp => hp))
  simpa [chart,Function.comp_def] using hh
/-- Identity on actual points is analytic from the constructed real-plane atlas
back to the original complex-coordinate real analytic atlas. -/
theorem identity_to_complex [IsManifold C ω M] :
    letI := chartedSpace M
    ContMDiff P C ω (fun p : M => p) := by
  letI := chartedSpace M
  letI : IsManifold P ω M := analytic_manifold
  apply contMDiff_iff.mpr
  refine ⟨continuous_id,?_⟩
  intro x y
  have hh := (StructureGroupoid.compatible (contDiffGroupoid ω C)
    (chart_mem_atlas ℂ x) (chart_mem_atlas ℂ y)).1
  change ContDiffOn ℝ ω (C ∘ ((chartAt ℂ x).symm.trans (chartAt ℂ y)) ∘ (C).symm)
    ((C).symm ⁻¹' ((chartAt ℂ x).symm.trans (chartAt ℂ y)).source ∩ range C) at hh
  simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.comp_id,
    Function.id_comp,Set.preimage_id_eq,Set.range_id,Set.inter_univ,id_eq] at hh
  have hi : ContDiffOn ℝ ω coordinates.symm
      (coordinates.symm ⁻¹' ((chartAt ℂ x).symm.trans (chartAt ℂ y)).source) :=
    coordinates.symm.contDiff.contDiffOn
  have hs := hh.comp hi (fun p hp => hp)
  simp only [extChartAt_coe,extChartAt_coe_symm,extChartAt_source,extChartAt_target,
    modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.comp_id,Function.id_comp,
    Set.preimage_id_eq,Set.range_id,Set.inter_univ,id_eq]
  change ContDiffOn ℝ ω ((chartAt ℂ y) ∘ (chart (chartAt ℂ x)).symm)
    ((chart (chartAt ℂ x)).target ∩ (chart (chartAt ℂ x)).symm ⁻¹' (chartAt ℂ y).source)
  convert hs using 1 <;> ext p <;> simp [chart,Function.comp_def,Equiv.image_eq_preimage_symm]

/-- The reverse identity is analytic as well; this is a change of chart model
on the same topological points, not a geometric identification of two metrics. -/
theorem identity_to_real [IsManifold C ω M] :
    letI := chartedSpace M
    ContMDiff C P ω (fun p : M => p) := by
  letI := chartedSpace M
  letI : IsManifold P ω M := analytic_manifold
  apply contMDiff_iff.mpr
  refine ⟨continuous_id,?_⟩
  intro x y
  have hh := (StructureGroupoid.compatible (contDiffGroupoid ω C)
    (chart_mem_atlas ℂ x) (chart_mem_atlas ℂ y)).1
  change ContDiffOn ℝ ω (C ∘ ((chartAt ℂ x).symm.trans (chartAt ℂ y)) ∘ (C).symm)
    ((C).symm ⁻¹' ((chartAt ℂ x).symm.trans (chartAt ℂ y)).source ∩ range C) at hh
  simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.comp_id,
    Function.id_comp,Set.preimage_id_eq,Set.range_id,Set.inter_univ,id_eq] at hh
  have hs := coordinates.contDiff.comp_contDiffOn hh
  simp only [extChartAt_coe,extChartAt_coe_symm,extChartAt_source,extChartAt_target,
    modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.comp_id,Function.id_comp,
    Set.preimage_id_eq,Set.range_id,Set.inter_univ,id_eq]
  change ContDiffOn ℝ ω ((chart (chartAt ℂ y)) ∘ (chartAt ℂ x).symm)
    ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' (chart (chartAt ℂ y)).source)
  simpa [chart,Function.comp_def] using hs

/-- Real analytic scalar functions retain the exact same pointwise values under
the model change. No supplied function-compatibility predicate is used. -/
theorem scalar_analytic [IsManifold C ω M] (f : M → ℝ)
    (hf : ContMDiff C 𝓘(ℝ,ℝ) ω f) :
    letI := chartedSpace M
    ContMDiff P 𝓘(ℝ,ℝ) ω f := by
  letI := chartedSpace M
  letI : IsManifold P ω M := analytic_manifold
  exact hf.comp identity_to_complex

theorem map_analytic [IsManifold C ω M] (f : M → M) (hf : ContMDiff C C ω f) :
    letI := chartedSpace M
    ContMDiff P P ω f := by
  letI := chartedSpace M
  letI : IsManifold P ω M := analytic_manifold
  exact identity_to_real.comp (hf.comp identity_to_complex)

/-- Smooth scalar data also pass unchanged; analyticity is needed only for the
model identities, not for the supplied scalar function. -/
theorem scalar_smooth [IsManifold C ω M] (f : M → ℝ)
    (hf : ContMDiff C 𝓘(ℝ,ℝ) ∞ f) :
    letI := chartedSpace M
    ContMDiff P 𝓘(ℝ,ℝ) ∞ f := by
  letI := chartedSpace M
  letI : IsManifold P ω M := analytic_manifold
  exact hf.comp (identity_to_complex.of_le (by simp))

/-- A genuine analytic diffeomorphism between the two actual model structures
has identity point maps in both directions. -/
def modelEquiv [IsManifold C ω M] :
    letI := chartedSpace M
    Diffeomorph P C M M ω := by
  letI := chartedSpace M
  exact { (Equiv.refl M) with
    contMDiff_toFun := identity_to_complex
    contMDiff_invFun := identity_to_real }

/-- Actual analytic automorphisms keep their point maps and inverse after changing
models. Metric preservation is a separate, unchanged obligation. -/
def diffeomorph [IsManifold C ω M] (F : Diffeomorph C C M M ω) :
    letI := chartedSpace M
    Diffeomorph P P M M ω := by
  letI := chartedSpace M
  exact { F.toEquiv with
    contMDiff_toFun := map_analytic F F.contMDiff
    contMDiff_invFun := map_analytic F.symm F.symm.contMDiff }

theorem diffeomorph_apply [IsManifold C ω M] (F : Diffeomorph C C M M ω) (x : M) :
    (letI := chartedSpace M; diffeomorph F x)=F x := rfl

theorem diffeomorph_symm_apply [IsManifold C ω M] (F : Diffeomorph C C M M ω) (x : M) :
    (letI := chartedSpace M; (diffeomorph F).symm x)=F.symm x := rfl

/-- A nonconstant actual coordinate function stays analytic on the constructed
plane atlas; the equalities test genuine complex points. -/
theorem real_part_model :
    (letI := chartedSpace ℂ
     ContMDiff P 𝓘(ℝ,ℝ) ω (fun z : ℂ => z.re)) ∧
    (Complex.I+1).re=1 ∧ (0 : ℂ).re=0 := by
  refine ⟨scalar_analytic _ Complex.reCLM.contDiff.contMDiff,?_,?_⟩ <;> norm_num

theorem norm_model : ‖coordinates (1+Complex.I)‖=1 ∧ ‖(1+Complex.I : ℂ)‖^2=2 := by
  constructor
  · change ‖((1+Complex.I).re,(1+Complex.I).im)‖=1
    norm_num [Prod.norm_def]
  · rw [← Complex.normSq_eq_norm_sq]
    norm_num [Complex.normSq_apply]

end Bolza.ThinPartRealModel
