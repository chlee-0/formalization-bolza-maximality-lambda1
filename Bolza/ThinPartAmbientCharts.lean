/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartEmbeddedCollar

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartAmbientCharts
open Topology MeasureTheory
open scoped UpperHalfPlane ContDiff Manifold
open ThinPartFermi ThinPartFermiQuotient ThinPartEmbeddedCollar
local notation "P" => 𝓘(ℝ, Plane)
local notation "C" => 𝓘(ℝ, ℂ)
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ))

/-- Evaluation of the specified actual native hyperbolic isometries. -/
def action : MulAction Γ ℍ where
  smul g z := (g : ℍ ≃ᵢ ℍ) z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Explicit local freeness/proper discontinuity input on the actual upper half-plane. -/
def LocalDisjoint : Prop :=
  ∀ z : ℍ, ∃ U ∈ nhds z, ∀ g : Γ, (((g : ℍ ≃ᵢ ℍ) '' U) ∩ U).Nonempty → g = 1

/-- Analyticity is a separate action input; it is not inferred from quotient topology. -/
def AnalyticAction : Prop := ∀ g : Γ, ContMDiff C C ω (g : ℍ ≃ᵢ ℍ)

theorem projection_invariant (g : Γ) (z : ℍ) :
    ambientProjection Γ ((g : ℍ ≃ᵢ ℍ) z) = ambientProjection Γ z :=
  ((ambientProjection_eq_iff Γ z _).mpr ⟨g,rfl⟩).symm

theorem projection_covering_action (h : LocalDisjoint Γ) :
    letI : MulAction Γ ℍ := action Γ
    IsQuotientCoveringMap (ambientProjection Γ) Γ := by
  letI : MulAction Γ ℍ := action Γ
  refine { toIsQuotientMap := isQuotientMap_quotient_mk' (s := ambientOrbit Γ)
           continuous_const_smul := ?_
           apply_eq_iff_mem_orbit := ?_
           disjoint := h }
  · intro g
    exact (g : ℍ ≃ᵢ ℍ).continuous
  · intro z u
    change ambientProjection Γ z = ambientProjection Γ u ↔ ∃ g : Γ, (g : ℍ ≃ᵢ ℍ) u = z
    exact eq_comm.trans (ambientProjection_eq_iff Γ u z)

theorem projection_covering (h : LocalDisjoint Γ) : IsCoveringMap (ambientProjection Γ) := by
  letI : MulAction Γ ℍ := action Γ
  exact (projection_covering_action Γ h).isCoveringMap

theorem projection_localHomeomorph (h : LocalDisjoint Γ) : IsLocalHomeomorph (ambientProjection Γ) :=
  (projection_covering Γ h).isLocalHomeomorph

/-- An actual inverse branch of the actual ambient orbit projection. -/
def branch (h : LocalDisjoint Γ) (z : ℍ) : OpenPartialHomeomorph (Ambient Γ) ℍ :=
  (projection_localHomeomorph Γ h).localInverseAt z

theorem branch_symm (h : LocalDisjoint Γ) (z : ℍ) :
    (branch Γ h z).symm = ambientProjection Γ :=
  (projection_localHomeomorph Γ h).localInverseAt_symm z

theorem branch_source (h : LocalDisjoint Γ) (z : ℍ) :
    ambientProjection Γ z ∈ (branch Γ h z).source :=
  (projection_localHomeomorph Γ h).apply_self_mem_localInverseAt_source

theorem branch_center (h : LocalDisjoint Γ) (z : ℍ) :
    branch Γ h z (ambientProjection Γ z) = z :=
  (projection_localHomeomorph Γ h).localInverseAt_apply_self

theorem branch_section (h : LocalDisjoint Γ) (z : ℍ) (q : Ambient Γ)
    (hq : q ∈ (branch Γ h z).source) : ambientProjection Γ (branch Γ h z q) = q :=
  (projection_localHomeomorph Γ h).apply_localInverseAt_of_mem hq

/-- The local disjointness premise forces a free action on actual hyperbolic points. -/
theorem localDisjoint_free (h : LocalDisjoint Γ) (g : Γ) (z : ℍ)
    (hz : (g : ℍ ≃ᵢ ℍ) z = z) : g = 1 := by
  obtain ⟨U,hU,hd⟩ := h z
  have hu : z ∈ U := mem_of_mem_nhds hU
  exact hd g ⟨z,⟨z,hu,hz⟩,hu⟩

/-- Every overlap agrees near the point with one fixed actual deck isometry. -/
theorem branch_change_germ (h : LocalDisjoint Γ) (z u : ℍ)
    (hu : ambientProjection Γ u ∈ (branch Γ h z).source) :
    ∃ g : Γ, (fun v => branch Γ h z (ambientProjection Γ v)) =ᶠ[nhds u]
      (fun v => (g : ℍ ≃ᵢ ℍ) v) := by
  let e := branch Γ h z
  obtain ⟨g,hg⟩ := (ambientProjection_eq_iff Γ u (e (ambientProjection Γ u))).mp
    (branch_section Γ h z _ hu).symm
  have ht : (g : ℍ ≃ᵢ ℍ) u ∈ e.target := by rw [hg]; exact e.map_source hu
  have hn := (g : ℍ ≃ᵢ ℍ).continuous.continuousAt.preimage_mem_nhds
    (e.open_target.mem_nhds ht)
  refine ⟨g,?_⟩
  filter_upwards [hn] with v hv
  have hi := e.right_inv hv
  change e (e.symm ((g : ℍ ≃ᵢ ℍ) v)) = (g : ℍ ≃ᵢ ℍ) v at hi
  rw [branch_symm,projection_invariant] at hi
  exact hi

theorem branch_change_analytic (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (z u : ℍ)
    (hu : ambientProjection Γ u ∈ (branch Γ h z).source) :
    ContMDiffAt C C ω (fun v => branch Γ h z (ambientProjection Γ v)) u := by
  obtain ⟨g,hg⟩ := branch_change_germ Γ h z u hu
  exact (ha g u).congr_of_eventuallyEq hg

/-- Use the already checked global analytic Fermi coordinates only as upstairs coordinates. -/
def localChart (h : LocalDisjoint Γ) (z : ℍ) : OpenPartialHomeomorph (Ambient Γ) Plane :=
  (branch Γ h z).trans (homeomorph 1 one_ne_zero).symm.toOpenPartialHomeomorph

theorem localChart_apply (h : LocalDisjoint Γ) (z : ℍ) (q : Ambient Γ) :
    localChart Γ h z q = inverse 1 (branch Γ h z q) := rfl

theorem localChart_symm (h : LocalDisjoint Γ) (z : ℍ) (p : Plane) :
    (localChart Γ h z).symm p = ambientProjection Γ (lift 1 p) := by
  change (branch Γ h z).symm (lift 1 p) = _
  rw [branch_symm]

theorem localChart_source (h : LocalDisjoint Γ) (z : ℍ) :
    (localChart Γ h z).source = (branch Γ h z).source := by
  ext q
  change (q ∈ (branch Γ h z).source ∧ branch Γ h z q ∈ Set.univ) ↔ _
  simp

theorem localChart_cover (h : LocalDisjoint Γ) (z : ℍ) :
    ambientProjection Γ z ∈ (localChart Γ h z).source := by
  rw [localChart_source]
  exact branch_source Γ h z

theorem transition_analytic (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (z u : ℍ) :
    ContDiffOn ℝ ω ((localChart Γ h z).symm.trans (localChart Γ h u))
      ((localChart Γ h z).symm.trans (localChart Γ h u)).source := by
  intro p hp
  have ht := hp.2
  change (localChart Γ h z).symm p ∈ (localChart Γ h u).source at ht
  rw [localChart_symm,localChart_source] at ht
  have hm := (ThinPartFermiCovering.inverse_analytic 1 (branch Γ h u (ambientProjection Γ (lift 1 p)))).comp p
    ((branch_change_analytic Γ h ha u (lift 1 p) ht).comp p
      (ThinPartFermiCovering.lift_analytic 1 p))
  have he : ((localChart Γ h z).symm.trans (localChart Γ h u)) =
      (fun p => inverse 1 (branch Γ h u (ambientProjection Γ (lift 1 p)))) := by
    funext v
    change localChart Γ h u ((localChart Γ h z).symm v) = _
    rw [localChart_symm,localChart_apply]
  rw [he]
  exact hm.contDiffAt.contDiffWithinAt

/-- The quotient atlas is derived from actual covering branches, with the original quotient topology. -/
def chartedSpace (h : LocalDisjoint Γ) : ChartedSpace Plane (Ambient Γ) where
  atlas := {e | ∃ z : ℍ, e = localChart Γ h z}
  chartAt q := localChart Γ h q.out
  mem_chart_source q := by
    have ht := localChart_cover Γ h q.out
    simpa only [ambientProjection,Quotient.out_eq] using ht
  chart_mem_atlas q := ⟨q.out,rfl⟩

/-- Analyticity of the specified deck maps derives the actual quotient analytic manifold. -/
theorem analytic_manifold (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    letI := chartedSpace Γ h
    IsManifold P ω (Ambient Γ) := by
  letI := chartedSpace Γ h
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨z,rfl⟩ := he
  obtain ⟨u,rfl⟩ := he'
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
    Function.comp_id,Function.id_comp,Set.preimage_id_eq,Set.range_id,Set.inter_univ,id_eq]
    using transition_analytic Γ h ha z u


/-- Every actual quotient chart belongs to the constructed atlas. -/
theorem chart_mem (h : LocalDisjoint Γ) (z : ℍ) :
    letI := chartedSpace Γ h
    localChart Γ h z ∈ atlas Plane (Ambient Γ) := ⟨z,rfl⟩

theorem chart_analytic (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (z : ℍ) (q : Ambient Γ)
    (hq : q ∈ (localChart Γ h z).source) :
    letI := chartedSpace Γ h
    ContMDiffAt P P ω (localChart Γ h z) q := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  exact contMDiffAt_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (chart_mem Γ h z)) hq

/-- The actual orbit projection is analytic for the derived quotient atlas. -/
theorem projection_analytic (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    letI := chartedSpace Γ h
    ContMDiff C P ω (ambientProjection Γ) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro z
  refine contMDiffAt_iff_target.mpr ⟨(ambientProjection_continuous Γ).continuousAt,?_⟩
  have hu : ambientProjection Γ z ∈ (branch Γ h (ambientProjection Γ z).out).source := by
    have hh := mem_chart_source Plane (ambientProjection Γ z)
    change ambientProjection Γ z ∈ (localChart Γ h (ambientProjection Γ z).out).source at hh
    rwa [localChart_source] at hh
  change ContMDiffAt C P ω
    (fun u => inverse 1 (branch Γ h (ambientProjection Γ z).out (ambientProjection Γ u))) z
  exact (ThinPartFermiCovering.inverse_analytic 1 _).comp z
    (branch_change_analytic Γ h ha _ z hu)

/-- Actual local inverse branches are analytic, not merely continuous sections. -/
theorem branch_analytic (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (z : ℍ) (q : Ambient Γ)
    (hq : q ∈ (branch Γ h z).source) :
    letI := chartedSpace Γ h
    ContMDiffAt P C ω (branch Γ h z) q := by
  letI := chartedSpace Γ h
  have hc : q ∈ (localChart Γ h z).source := by rwa [localChart_source]
  have hm := (ThinPartFermiCovering.lift_analytic 1 _).comp q (chart_analytic Γ h ha z q hc)
  have he : (lift 1) ∘ (localChart Γ h z) = branch Γ h z := by
    funext u
    exact inverse_right 1 one_ne_zero _
  rwa [he] at hm

theorem branch_differentiable (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (z : ℍ) :
    letI := chartedSpace Γ h
    (branch Γ h z).MDifferentiable P C := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  constructor
  · intro q hq
    exact ((branch_analytic Γ h ha z q hq).mdifferentiableAt (by simp)).mdifferentiableWithinAt
  · intro u hu
    rw [branch_symm]
    exact ((projection_analytic Γ h ha).mdifferentiable (by simp) u).mdifferentiableWithinAt

/-- The actual projection differential is bijective, from the actual inverse branch. -/
theorem projection_tangent_bijective (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (z : ℍ) :
    letI := chartedSpace Γ h
    Function.Bijective (mfderiv C P (ambientProjection Γ) z) := by
  letI := chartedSpace Γ h
  have ht := (projection_localHomeomorph Γ h).self_mem_localInverseAt_target (x := z)
  have hh := (branch_differentiable Γ h ha z).symm.mfderiv_bijective ht
  change Function.Bijective (mfderiv C P ((branch Γ h z).symm : ℍ → Ambient Γ) z) at hh
  rw [branch_symm Γ h z] at hh
  exact hh

/-- The descended entire cylinder map is locally analytic before collar restriction. -/
theorem ambientMap_analytic (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (ell : ℝ) [NeZero ell] (hΓ : periodGroup ell ≤ Γ) :
    letI := chartedSpace Γ h
    ContMDiff P P ω (ambientMap ell Γ hΓ) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro q
  let a := ThinPartFermiTangent.cut ell q
  have hq := ThinPartFermiTangent.cut_source ell q
  have hm := (projection_analytic Γ h ha (ThinPartFermiCovering.localLift ell a q)).comp q
    (ThinPartFermiCovering.localLift_analytic ell a q hq)
  apply hm.congr_of_eventuallyEq
  have hn := (ThinPartFermiQuotient.localChart ell (NeZero.ne ell) a).open_source.mem_nhds hq
  filter_upwards [hn] with u hu
  change ambientMap ell Γ hΓ u = ambientProjection Γ (ThinPartFermiCovering.localLift ell a u)
  rw [← ambientMap_mk ell Γ hΓ,ThinPartFermiCovering.localLift_section ell a u hu]


/-- Actual chain rule for the descended cylinder map and the two quotient projections. -/
theorem ambientMap_projection_tangent (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (ell : ℝ) [NeZero ell] (hΓ : periodGroup ell ≤ Γ) (z : ℍ) (v : TangentSpace C z) :
    letI := chartedSpace Γ h
    mfderiv P P (ambientMap ell Γ hΓ) (quotientMap ell z)
      (mfderiv C P (quotientMap ell) z v) = mfderiv C P (ambientProjection Γ) z v := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  have ht := mfderiv_comp_apply_of_eq z
    ((ambientMap_analytic Γ h ha ell hΓ).mdifferentiable (by simp) (quotientMap ell z))
    ((ThinPartFermiCovering.quotientMap_analytic ell).mdifferentiable (by simp) z) rfl v
  have he : (ambientMap ell Γ hΓ) ∘ (quotientMap ell) = ambientProjection Γ :=
    funext (ambientMap_mk ell Γ hΓ)
  rw [he] at ht
  exact ht.symm

/-- Actual cylinder-to-ambient tangent action is bijective; no collar metric is assumed. -/
theorem ambientMap_tangent_bijective (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (ell : ℝ) [NeZero ell] (hΓ : periodGroup ell ≤ Γ) (q : Space ell) :
    letI := chartedSpace Γ h
    Function.Bijective (mfderiv P P (ambientMap ell Γ hΓ) q) := by
  letI := chartedSpace Γ h
  obtain ⟨z,rfl⟩ := (quotientMap_openQuotient ell (NeZero.ne ell)).surjective q
  have hs := ThinPartFermiCovering.quotientMap_tangent_bijective ell z
  have ht := projection_tangent_bijective Γ h ha z
  constructor
  · intro u v huv
    obtain ⟨u0,rfl⟩ := hs.2 u
    obtain ⟨v0,rfl⟩ := hs.2 v
    rw [ambientMap_projection_tangent Γ h ha ell hΓ z u0,
      ambientMap_projection_tangent Γ h ha ell hΓ z v0] at huv
    exact congrArg (mfderiv C P (quotientMap ell) z) (ht.1 huv)
  · intro u
    obtain ⟨v,hv⟩ := ht.2 u
    exact ⟨mfderiv C P (quotientMap ell) z v,
      (ambientMap_projection_tangent Γ h ha ell hΓ z v).trans hv⟩


/-- Actual local inverse from the ambient quotient back to the cylinder. -/
def cylinderBranch (h : LocalDisjoint Γ) (ell : ℝ) [NeZero ell] (z : ℍ)
    (q : Ambient Γ) : Space ell := quotientMap ell (branch Γ h z q)

theorem cylinderBranch_analytic (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (ell : ℝ) [NeZero ell] (z : ℍ) (q : Ambient Γ)
    (hq : q ∈ (branch Γ h z).source) :
    letI := chartedSpace Γ h
    ContMDiffAt P P ω (cylinderBranch Γ h ell z) q := by
  letI := chartedSpace Γ h
  exact (ThinPartFermiCovering.quotientMap_analytic ell _).comp q (branch_analytic Γ h ha z q hq)

/-- This is a genuine local section of the descended cylinder map. -/
theorem cylinderBranch_section (h : LocalDisjoint Γ) (ell : ℝ) [NeZero ell]
    (hΓ : periodGroup ell ≤ Γ) (z : ℍ) (q : Ambient Γ)
    (hq : q ∈ (branch Γ h z).source) :
    ambientMap ell Γ hΓ (cylinderBranch Γ h ell z q) = q := by
  rw [cylinderBranch,ambientMap_mk,branch_section Γ h z q hq]

/-- The other inverse law holds on an actual neighborhood of the chosen cylinder point. -/
theorem cylinderBranch_retraction (h : LocalDisjoint Γ) (ell : ℝ) [NeZero ell]
    (hΓ : periodGroup ell ≤ Γ) (z : ℍ) :
    (fun q => cylinderBranch Γ h ell z (ambientMap ell Γ hΓ q)) =ᶠ[nhds (quotientMap ell z)]
      (fun q => q) := by
  rw [← (ThinPartFermiPaths.quotient_isCoveringMap ell).isLocalHomeomorph.map_nhds_eq z]
  change ∀ᶠ u in nhds z, cylinderBranch Γ h ell z
    (ambientMap ell Γ hΓ (quotientMap ell u)) = quotientMap ell u
  have ht := (projection_localHomeomorph Γ h).self_mem_localInverseAt_target (x := z)
  filter_upwards [(branch Γ h z).open_target.mem_nhds ht] with u hu
  rw [ambientMap_mk,cylinderBranch]
  have he := (branch Γ h z).right_inv hu
  rw [branch_symm Γ h z] at he
  rw [he]

/-- Exact cylinder center, including its actual representative rather than just orbit membership. -/
theorem cylinderBranch_center (h : LocalDisjoint Γ) (ell : ℝ) [NeZero ell] (z : ℍ) :
    cylinderBranch Γ h ell z (ambientProjection Γ z) = quotientMap ell z := by
  rw [cylinderBranch,branch_center]


/-- Actual integer-dilation action realizes the analytic action premise. -/
theorem shift_analytic (ell : ℝ) [NeZero ell] (t : ℝ) : ContMDiff C C ω (shift ell t) := by
  have ht : ContDiff ℝ ω (fun p : Plane => (p.1,p.2+t)) :=
    contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
  have he : shift ell t = (lift ell) ∘ (fun p : Plane => (p.1,p.2+t)) ∘ inverse ell := by
    funext z
    apply (homeomorph ell (NeZero.ne ell)).symm.injective
    change inverse ell (shift ell t z) = inverse ell (lift ell _)
    rw [inverse_shift ell (NeZero.ne ell),inverse_left ell (NeZero.ne ell)]
    rfl
  rw [he]
  exact (ThinPartFermiCovering.lift_analytic ell).comp
    (ht.contMDiff.comp (ThinPartFermiCovering.inverse_analytic ell))

theorem cyclic_analytic (ell : ℝ) [NeZero ell] : AnalyticAction (periodGroup ell) := by
  intro g
  obtain ⟨n,hn⟩ := (periodGroup_iff ell (g : ℍ ≃ᵢ ℍ)).mp g.property
  change ContMDiff C C ω (g : ℍ ≃ᵢ ℍ)
  rw [hn]
  exact shift_analytic ell n

/-- Genuine disjoint angular strips realize local freeness, without assuming properness. -/
theorem cyclic_localDisjoint (ell : ℝ) [NeZero ell] : LocalDisjoint (periodGroup ell) := by
  intro z
  obtain ⟨U,hU,hd⟩ := ThinPartFermiPaths.strip_disjoint ell z
  refine ⟨U,hU,?_⟩
  intro g hg
  obtain ⟨n,hn⟩ := (periodGroup_iff ell (g : ℍ ≃ᵢ ℍ)).mp g.property
  have hz : n = 0 := hd n (by simpa only [hn,shiftEquiv_apply] using hg)
  apply Subtype.ext
  apply IsometryEquiv.ext
  intro u
  rw [hn,hz,Int.cast_zero,shiftEquiv_apply]
  exact shift_zero ell (NeZero.ne ell) u

/-- The cyclic quotient has a genuine nonzero projected tangent at the actual point i. -/
theorem genuine_cyclic_tangent (ell : ℝ) [NeZero ell] :
    letI := chartedSpace (periodGroup ell) (cyclic_localDisjoint ell)
    mfderiv C P (ambientProjection (periodGroup ell)) UpperHalfPlane.I
      ((ThinPartFermiCovering.complexTangent UpperHalfPlane.I).symm 1) ≠ 0 := by
  letI := chartedSpace (periodGroup ell) (cyclic_localDisjoint ell)
  intro hz
  have ht := projection_tangent_bijective (periodGroup ell)
    (cyclic_localDisjoint ell) (cyclic_analytic ell) UpperHalfPlane.I
  have hh := ht.1 (hz.trans (map_zero (mfderiv C P
    (ambientProjection (periodGroup ell)) UpperHalfPlane.I)).symm)
  have hc := congrArg (ThinPartFermiCovering.complexTangent UpperHalfPlane.I) hh
  exact one_ne_zero (by simpa only [ContinuousLinearEquiv.apply_symm_apply,map_zero] using hc)

end Bolza.ThinPartAmbientCharts
