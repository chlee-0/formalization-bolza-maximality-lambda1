/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartBisectorMeasure

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartQuotientNullity
open Topology MeasureTheory Set Metric
open scoped UpperHalfPlane
open ThinPartEmbeddedCollar ThinPartAmbientCharts

/-- Each actual local inverse contains a closed native ball of positive radius. -/
theorem branch_closedBall (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (z : ℍ) :
    ∃ r>0, closedBall z r ⊆ (branch Γ h z).target := by
  have hz : z ∈ (branch Γ h z).target :=
    (projection_localHomeomorph Γ h).self_mem_localInverseAt_target
  obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.mp (branch Γ h z).open_target z hz
  refine ⟨e/2,half_pos he,?_⟩
  intro u hu
  apply hball
  change dist u z < e
  have hu' : dist u z ≤ e/2 := hu
  linarith

/-- Literal Gram-area transport on a branch subset with a measurable actual projected image. -/
theorem projection_branch_area (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (ha : AnalyticAction Γ) (z : ℍ) (K : Set ℍ)
    (hKU : K ⊆ (branch Γ h z).target)
    (hm : MeasurableSet (ambientProjection Γ '' K)) :
    ThinPartAmbientVolume.metricVolume Γ h (ambientProjection Γ '' K) =
      (volume : Measure ℍ) K := by
  have hi : InjOn (ambientProjection Γ) (branch Γ h z).target := by
    have hh := (branch Γ h z).symm.injOn
    change InjOn (branch Γ h z).symm (branch Γ h z).target at hh
    rwa [branch_symm] at hh
  have hpre : ambientProjection Γ ⁻¹' (ambientProjection Γ '' K) ∩
      (branch Γ h z).target = K := by
    ext u
    constructor
    · rintro ⟨⟨v,hv,hvu⟩,hu⟩
      exact hi (hKU hv) hu hvu ▸ hv
    · intro hu
      exact ⟨⟨u,hu,rfl⟩,hKU hu⟩
  have him : ambientProjection Γ '' K ⊆ (branch Γ h z).source := by
    rintro q ⟨u,hu,rfl⟩
    have hh := (branch Γ h z).symm.map_source (hKU hu)
    rwa [branch_symm Γ h z] at hh
  have he := congrArg
    (fun μ : Measure (Ambient Γ) => μ (ambientProjection Γ '' K))
    (ThinPartAmbientVolume.projection_branch_measurePreserving Γ h ha z).map_eq
  rw [Measure.map_apply (ambientProjection_continuous Γ).measurable hm,
    Measure.restrict_apply ((ambientProjection_continuous Γ).measurable hm),
    Measure.restrict_apply hm,hpre,Set.inter_eq_left.mpr him] at he
  exact he.symm

/-- Literal Gram-area transport on a compact subset of one actual injective branch. -/
theorem projection_compact_area (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (ha : AnalyticAction Γ) (z : ℍ) (K : Set ℍ) (hK : IsCompact K)
    (hKU : K ⊆ (branch Γ h z).target) :
    ThinPartAmbientVolume.metricVolume Γ h (ambientProjection Γ '' K) =
      (volume : Measure ℍ) K := by
  letI := ThinPartAmbientLocalTests.ambient_t2 Γ h
  exact projection_branch_area Γ h ha z K hKU
    (hK.image (ambientProjection_continuous Γ)).isClosed.measurableSet

/-- Finite compact branch pieces transport upstairs nullity to the actual quotient Gram measure. -/
theorem projection_compact_null (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (ha : AnalyticAction Γ) (K : Set ℍ) (hK : IsCompact K)
    (hnull : (volume : Measure ℍ) K = 0) :
    ThinPartAmbientVolume.metricVolume Γ h (ambientProjection Γ '' K) = 0 := by
  classical
  choose r hr hb using branch_closedBall Γ h
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun z : ℍ => ball z (r z))
    (fun _ => isOpen_ball) (fun z _ => mem_iUnion.mpr ⟨z,mem_ball_self (hr z)⟩)
  let piece (z : ℍ) : Set ℍ := K ∩ closedBall z (r z)
  have hp (z : ℍ) : ThinPartAmbientVolume.metricVolume Γ h
      (ambientProjection Γ '' piece z) = 0 := by
    have hpiece : IsCompact (piece z) :=
      hK.of_isClosed_subset (hK.isClosed.inter isClosed_closedBall) inter_subset_left
    rw [projection_compact_area Γ h ha z (piece z) hpiece (fun u hu => hb z hu.2)]
    exact measure_mono_null inter_subset_left hnull
  have hu : ThinPartAmbientVolume.metricVolume Γ h
      (⋃ z : s, ambientProjection Γ '' piece (z : ℍ)) = 0 := by
    apply measure_iUnion_null
    intro z
    exact hp z
  apply measure_mono_null _ hu
  rintro q ⟨z,hz,rfl⟩
  obtain ⟨u,hu,hzu⟩ := mem_iUnion₂.mp (hs hz)
  exact mem_iUnion.mpr ⟨⟨u,hu⟩,z,⟨hz,ball_subset_closedBall hzu⟩,rfl⟩

/-- The actual frontier is compact when the native quotient is compact. -/
theorem cell_frontier_compact (Γ : Subgroup (ℍ ≃ᵢ ℍ))
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    IsCompact (frontier (ThinPartNativeDirichlet.cell Γ x)) := by
  apply (ThinPartNativeDirichlet.cell_compact Γ x).of_isClosed_subset isClosed_frontier
  intro z hz
  change z ∈ closure (ThinPartNativeDirichlet.cell Γ x) \
    interior (ThinPartNativeDirichlet.cell Γ x) at hz
  have hc := hz.1
  rwa [(ThinPartNativeDirichlet.cell_closed Γ x).closure_eq] at hc

/-- The image of the whole actual cell frontier is null for the actual quotient Gram volume. -/
theorem projected_cell_frontier_null (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (ha : AnalyticAction Γ) [CompactSpace (Ambient Γ)] (x : ℍ) :
    ThinPartAmbientVolume.metricVolume Γ h
      (ambientProjection Γ '' frontier (ThinPartNativeDirichlet.cell Γ x)) = 0 :=
  projection_compact_null Γ h ha _ (cell_frontier_compact Γ x)
    (ThinPartBisectorMeasure.cell_frontier_null Γ h x)

/-- Every genuine projected native point has zero actual quotient Gram volume. -/
theorem projected_point_null (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (ha : AnalyticAction Γ) (z : ℍ) :
    ThinPartAmbientVolume.metricVolume Γ h {ambientProjection Γ z} = 0 := by
  have hn : (volume : Measure ℍ) {z} = 0 := by
    apply measure_mono_null _ (ThinPartBisectorMeasure.vertical_null z.re)
    intro u hu
    rw [mem_singleton_iff] at hu
    subst u
    rfl
  simpa only [Set.image_singleton] using
    projection_compact_null Γ h ha {z} isCompact_singleton hn

/-- Actual translated-cell overlaps are compact closed bisector pieces on compact quotients. -/
theorem cellOverlap_compact (Γ : Subgroup (ℍ ≃ᵢ ℍ)) [CompactSpace (Ambient Γ)]
    (x : ℍ) (g : Γ) : IsCompact (ThinPartBisectorMeasure.cellOverlap Γ x g) := by
  rw [ThinPartBisectorMeasure.cellOverlap_eq]
  apply (ThinPartNativeDirichlet.cell_compact Γ x).of_isClosed_subset _ inter_subset_left
  exact (ThinPartNativeDirichlet.cell_closed Γ x).inter
    (isClosed_eq (continuous_id.dist continuous_const) (continuous_id.dist continuous_const))

/-- Every nonidentity overlap has null image in the actual quotient measure. -/
theorem projected_overlap_null (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : Γ) (hg : g≠1) :
    ThinPartAmbientVolume.metricVolume Γ h
      (ambientProjection Γ '' ThinPartBisectorMeasure.cellOverlap Γ x g) = 0 :=
  projection_compact_null Γ h (ThinPartIsometryAnalytic.groups_analytic Γ) _
    (cellOverlap_compact Γ x g) (ThinPartBisectorMeasure.cellOverlap_null Γ h x g hg)

/-- The actual closed cell supplies a representative of every quotient point, including boundaries. -/
theorem cell_projects_surjective (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (x : ℍ) (q : Ambient Γ) :
    ∃ z∈ThinPartNativeDirichlet.cell Γ x, ambientProjection Γ z=q := by
  obtain ⟨g,z,hz,hgz⟩ := ThinPartNativeDirichlet.translates_cover Γ h x q.out
  have hp := projection_invariant Γ g z
  rw [hgz] at hp
  exact ⟨z,hz,hp.symm.trans (Quotient.out_eq q)⟩

/-- Outside all projected nonidentity overlaps the actual closed-cell representative is unique. -/
theorem unique_representative_off_overlaps (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (x : ℍ) (q : Ambient Γ)
    (hn : ∀ g : Γ, g≠1 → q ∉ ambientProjection Γ '' ThinPartBisectorMeasure.cellOverlap Γ x g) :
    ∃! z : ℍ, z∈ThinPartNativeDirichlet.cell Γ x ∧ ambientProjection Γ z=q := by
  obtain ⟨u,hu,hpu⟩ := cell_projects_surjective Γ h x q
  refine ⟨u,⟨hu,hpu⟩,?_⟩
  intro v hv
  by_contra hvu
  obtain ⟨g,hguv⟩ := (ambientProjection_eq_iff Γ u v).mp (hpu.trans hv.2.symm)
  have hg : g≠1 := by
    intro hg
    apply hvu
    simpa only [hg,OneMemClass.coe_one,IsometryEquiv.coe_one,id_eq] using hguv.symm
  exact hn g hg ⟨v,⟨hv.1,u,hu,hguv⟩,hv.2⟩

/-- The points without a unique actual closed-cell representative form a quotient Gram-null set. -/
theorem nonunique_representatives_null (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    ThinPartAmbientVolume.metricVolume Γ h
      {q | ¬ ∃! z : ℍ, z∈ThinPartNativeDirichlet.cell Γ x ∧ ambientProjection Γ z=q} = 0 := by
  classical
  obtain ⟨R,_,hR⟩ := ThinPartNativeDirichlet.cell_bound Γ x
  have hS := ThinPartNativeDirichlet.neighbors_finite Γ h x R
  let S : Finset Γ := hS.toFinset
  have hnull : ThinPartAmbientVolume.metricVolume Γ h
      (⋃ g : S, ⋃ (_ : (g : Γ)≠1),
        ambientProjection Γ '' ThinPartBisectorMeasure.cellOverlap Γ x (g : Γ)) = 0 := by
    apply measure_iUnion_null
    intro g
    apply measure_iUnion_null
    intro hg
    exact projected_overlap_null Γ h x (g : Γ) hg
  apply measure_mono_null _ hnull
  intro q hq
  by_contra hn
  apply hq
  apply unique_representative_off_overlaps Γ h x q
  intro g hg him
  obtain ⟨z,hz,hpz⟩ := him
  rw [ThinPartBisectorMeasure.cellOverlap_eq] at hz
  have hgn := ThinPartNativeDirichlet.active_subset_neighbors Γ x R hR ⟨z,hz.1,hz.2⟩
  have hgs : g∈S := by
    simpa only [S,Set.Finite.mem_toFinset] using hgn
  apply hn
  refine mem_iUnion.mpr ⟨⟨g,hgs⟩,mem_iUnion.mpr ⟨hg,z,?_,hpz⟩⟩
  rw [ThinPartBisectorMeasure.cellOverlap_eq]
  exact hz

end Bolza.ThinPartQuotientNullity
