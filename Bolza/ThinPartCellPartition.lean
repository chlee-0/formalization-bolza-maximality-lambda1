/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartQuotientNullity

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartCellPartition
open Topology MeasureTheory Set Metric
open scoped UpperHalfPlane
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartQuotientNullity

/-- Injectivity on the carrier identifies the image of each successive difference. -/
theorem projection_subset_diff_image (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (z : ℍ) (K T L : Set ℍ) (hKU : K ⊆ (branch Γ h z).target) (hTK : T ⊆ K) :
    ambientProjection Γ '' (T \ L) =
      (ambientProjection Γ '' T) \ (ambientProjection Γ '' (K ∩ L)) := by
  have hi : InjOn (ambientProjection Γ) (branch Γ h z).target := by
    have hh := (branch Γ h z).symm.injOn
    change InjOn (branch Γ h z).symm (branch Γ h z).target at hh
    rwa [branch_symm] at hh
  ext q
  constructor
  · rintro ⟨u,⟨hu,huL⟩,hpu⟩
    refine ⟨⟨u,hu,hpu⟩,?_⟩
    rintro ⟨v,⟨hv,hvL⟩,hpv⟩
    have he : v=u := hi (hKU hv) (hKU (hTK hu)) (hpv.trans hpu.symm)
    exact huL (he ▸ hvL)
  · rintro ⟨⟨u,hu,hpu⟩,hn⟩
    refine ⟨u,⟨hu,?_⟩,hpu⟩
    intro huL
    exact hn ⟨u,⟨hTK hu,huL⟩,hpu⟩

/-- Subtracting a closed set preserves projected Borel measurability inside a compact branch carrier. -/
theorem projection_subset_diff_measurable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (z : ℍ) (K T L : Set ℍ) (hK : IsCompact K) (hL : IsClosed L)
    (hKU : K ⊆ (branch Γ h z).target) (hTK : T ⊆ K)
    (hT : MeasurableSet (ambientProjection Γ '' T)) :
    MeasurableSet (ambientProjection Γ '' (T \ L)) := by
  letI := ThinPartAmbientLocalTests.ambient_t2 Γ h
  rw [projection_subset_diff_image Γ h z K T L hKU hTK]
  have hc : IsCompact (K ∩ L) :=
    hK.of_isClosed_subset (hK.isClosed.inter hL) inter_subset_left
  exact hT.diff (hc.image (ambientProjection_continuous Γ)).isClosed.measurableSet

/-- The existing finite disjointization has Borel projected images on actual compact branch carriers. -/
theorem projection_disjointed_measurable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    {n : ℕ} (b : Fin n → ℍ) (K : Fin n → Set ℍ)
    (hK : ∀ j, IsCompact (K j)) (hKU : ∀ j, K j ⊆ (branch Γ h (b j)).target)
    (j : Fin n) : MeasurableSet (ambientProjection Γ '' disjointed K j) := by
  letI := ThinPartAmbientLocalTests.ambient_t2 Γ h
  have hs : disjointed K j ⊆ K j ∧
      MeasurableSet (ambientProjection Γ '' disjointed K j) := by
    refine disjointedRec (f := K)
      (p := fun T : Set ℍ => T ⊆ K j ∧ MeasurableSet (ambientProjection Γ '' T))
      (i := j) ?_ ?_
    · intro T i hT
      exact ⟨sdiff_subset.trans hT.1,
        projection_subset_diff_measurable Γ h (b j) (K j) T (K i)
          (hK j) (hK i).isClosed (hKU j) hT.1 hT.2⟩
    · exact ⟨Subset.rfl,((hK j).image (ambientProjection_continuous Γ)).isClosed.measurableSet⟩
  exact hs.2

/-- Compact native sets have a constructed finite compact cover inside actual injective branches. -/
theorem compact_branch_cover (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (C : Set ℍ) (hC : IsCompact C) :
    ∃ (n : ℕ) (b : Fin n → ℍ) (K : Fin n → Set ℍ),
      (∀ j, IsCompact (K j) ∧ K j ⊆ C ∧ K j ⊆ (branch Γ h (b j)).target) ∧
      (⋃ j, K j) = C := by
  classical
  choose r hr hb using branch_closedBall Γ h
  obtain ⟨s,hs⟩ := hC.elim_finite_subcover (fun z : ℍ => ball z (r z))
    (fun _ => isOpen_ball) (fun z _ => mem_iUnion.mpr ⟨z,mem_ball_self (hr z)⟩)
  let e := (Fintype.equivFin s).symm
  let P (z : ℍ) := C ∩ closedBall z (r z)
  refine ⟨Fintype.card s,(fun j => (e j).val),(fun j => P (e j).val),?_,?_⟩
  · intro j
    refine ⟨hC.of_isClosed_subset (hC.isClosed.inter isClosed_closedBall) inter_subset_left,
      inter_subset_left,?_⟩
    intro u hu
    exact hb (e j).val hu.2
  · apply Set.Subset.antisymm
    · intro z hz
      obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      exact hj.1
    · intro z hz
      obtain ⟨u,hu,hzu⟩ := mem_iUnion₂.mp (hs hz)
      apply mem_iUnion.mpr
      refine ⟨e.symm ⟨u,hu⟩,?_⟩
      change z ∈ P (e (e.symm ⟨u,hu⟩)).val
      rw [e.apply_symm_apply]
      exact ⟨hz,ball_subset_closedBall hzu⟩

/-- A constructed finite Borel cell partition with injective branch carriers and exact piece areas. -/
theorem cell_borel_partition (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    ∃ (n : ℕ) (b : Fin n → ℍ) (K : Fin n → Set ℍ),
      (∀ j, IsCompact (K j) ∧ K j ⊆ ThinPartNativeDirichlet.cell Γ x ∧
        K j ⊆ (branch Γ h (b j)).target) ∧
      (∀ j, MeasurableSet (disjointed K j) ∧
        MeasurableSet (ambientProjection Γ '' disjointed K j) ∧
        ThinPartAmbientVolume.metricVolume Γ h (ambientProjection Γ '' disjointed K j) =
          (volume : Measure ℍ) (disjointed K j)) ∧
      Pairwise (fun i j => Disjoint (disjointed K i) (disjointed K j)) ∧
      (⋃ j, disjointed K j) = ThinPartNativeDirichlet.cell Γ x ∧
      (∀ j, disjointed K j ⊆ K j) := by
  obtain ⟨n,b,K,hK,hcover⟩ := compact_branch_cover Γ h _
    (ThinPartNativeDirichlet.cell_compact Γ x)
  have hm (j : Fin n) := projection_disjointed_measurable Γ h b K
    (fun i => (hK i).1) (fun i => (hK i).2.2) j
  refine ⟨n,b,K,hK,?_,disjoint_disjointed K,?_,disjointed_le K⟩
  · intro j
    have hmeas : MeasurableSet (disjointed K j) := by
      refine disjointedRec (f := K) (p := MeasurableSet) (i := j) ?_
        (hK j).1.isClosed.measurableSet
      intro T i hT
      exact hT.diff (hK i).1.isClosed.measurableSet
    refine ⟨hmeas,hm j,?_⟩
    exact projection_branch_area Γ h (ThinPartIsometryAnalytic.groups_analytic Γ) (b j)
      (disjointed K j) ((disjointed_le K j).trans (hK j).2.2) (hm j)
  · rw [iUnion_disjointed]
    exact hcover

/-- Distinct disjoint cell pieces can share projected points only in the null multiple-representative set. -/
theorem projected_partition_inter_null (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) {ι : Type*} (P : ι → Set ℍ)
    (hP : ∀ i, P i ⊆ ThinPartNativeDirichlet.cell Γ x)
    (hd : Pairwise (fun i j => Disjoint (P i) (P j))) (i j : ι) (hij : i≠j) :
    ThinPartAmbientVolume.metricVolume Γ h
      ((ambientProjection Γ '' P i) ∩ (ambientProjection Γ '' P j)) = 0 := by
  apply measure_mono_null _ (nonunique_representatives_null Γ h x)
  rintro q ⟨⟨u,hu,hpu⟩,v,hv,hpv⟩
  rintro ⟨z,hz,hunique⟩
  have huz : u=z := hunique u ⟨hP i hu,hpu⟩
  have hvz : v=z := hunique v ⟨hP j hv,hpv⟩
  have huv : u=v := huz.trans hvz.symm
  exact Set.disjoint_left.mp (hd hij) hu (huv.symm ▸ hv)

/-- The actual closed cell, with its restricted upstairs volume, projects to the whole quotient Gram measure. -/
theorem cell_projection_measurePreserving (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    MeasurePreserving (ambientProjection Γ)
      ((volume : Measure ℍ).restrict (ThinPartNativeDirichlet.cell Γ x))
      (ThinPartAmbientVolume.metricVolume Γ h) := by
  classical
  obtain ⟨n,b,K,hK,hpieces,hd,hcover,hsub⟩ := cell_borel_partition Γ h x
  refine ⟨(ambientProjection_continuous Γ).measurable,?_⟩
  apply Measure.ext
  intro A hA
  let T (j : Fin n) := disjointed K j ∩ ambientProjection Γ ⁻¹' A
  have hT (j : Fin n) : T j ⊆ ThinPartNativeDirichlet.cell Γ x :=
    inter_subset_left.trans ((hsub j).trans (hK j).2.1)
  have hTm (j : Fin n) : MeasurableSet (T j) :=
    (hpieces j).1.inter ((ambientProjection_continuous Γ).measurable hA)
  have hTim (j : Fin n) : ambientProjection Γ '' T j =
      (ambientProjection Γ '' disjointed K j) ∩ A := by
    ext q
    constructor
    · rintro ⟨z,⟨hz,hzA⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,hzA⟩
    · rintro ⟨⟨z,hz,hpz⟩,hqA⟩
      refine ⟨z,⟨hz,?_⟩,hpz⟩
      change ambientProjection Γ z ∈ A
      rw [hpz]
      exact hqA
  have hTimg (j : Fin n) : MeasurableSet (ambientProjection Γ '' T j) := by
    rw [hTim j]
    exact (hpieces j).2.1.inter hA
  have hTd : Pairwise (fun i j => Disjoint (T i) (T j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    exact Set.disjoint_left.mp (hd hij) hzi.1 hzj.1
  have hTc : (⋃ j, T j) = ThinPartNativeDirichlet.cell Γ x ∩
      ambientProjection Γ ⁻¹' A := by
    ext z
    constructor
    · intro hz
      obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      exact ⟨hT j hj,hj.2⟩
    · rintro ⟨hz,hzA⟩
      rw [← hcover] at hz
      obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨j,hj,hzA⟩
  have hTic : (⋃ j, ambientProjection Γ '' T j) = A := by
    ext q
    constructor
    · intro hq
      obtain ⟨j,hj⟩ := mem_iUnion.mp hq
      rw [hTim j] at hj
      exact hj.2
    · intro hq
      obtain ⟨z,hz,hpz⟩ := cell_projects_surjective Γ h x q
      rw [← hcover] at hz
      obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      refine mem_iUnion.mpr ⟨j,z,⟨hj,?_⟩,hpz⟩
      change ambientProjection Γ z ∈ A
      rw [hpz]
      exact hq
  have hTia : Pairwise (fun i j => AEDisjoint (ThinPartAmbientVolume.metricVolume Γ h)
      (ambientProjection Γ '' T i) (ambientProjection Γ '' T j)) := by
    intro i j hij
    exact projected_partition_inter_null Γ h x T hT hTd i j hij
  have harea (j : Fin n) : ThinPartAmbientVolume.metricVolume Γ h
      (ambientProjection Γ '' T j) = (volume : Measure ℍ) (T j) :=
    projection_branch_area Γ h (ThinPartIsometryAnalytic.groups_analytic Γ) (b j) (T j)
      (inter_subset_left.trans ((hsub j).trans (hK j).2.2)) (hTimg j)
  rw [Measure.map_apply (ambientProjection_continuous Γ).measurable hA,
    Measure.restrict_apply ((ambientProjection_continuous Γ).measurable hA),Set.inter_comm]
  calc
    (volume : Measure ℍ) (ThinPartNativeDirichlet.cell Γ x ∩ ambientProjection Γ ⁻¹' A) =
        ∑' j, (volume : Measure ℍ) (T j) := by
          rw [← hTc]
          exact measure_iUnion hTd hTm
    _ = ∑' j, ThinPartAmbientVolume.metricVolume Γ h (ambientProjection Γ '' T j) :=
      tsum_congr (fun j => (harea j).symm)
    _ = ThinPartAmbientVolume.metricVolume Γ h A := by
      rw [← hTic]
      exact (measure_iUnion₀ hTia (fun j => (hTimg j).nullMeasurableSet)).symm

/-- The entire native closed cell has exactly the actual quotient Gram area, with no Euler or numerical input. -/
theorem cell_total_area (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    ThinPartAmbientVolume.metricVolume Γ h univ =
      (volume : Measure ℍ) (ThinPartNativeDirichlet.cell Γ x) := by
  have he := congrArg (fun μ : Measure (Ambient Γ) => μ univ)
    (cell_projection_measurePreserving Γ h x).map_eq
  rw [Measure.map_apply (ambientProjection_continuous Γ).measurable MeasurableSet.univ,
    Set.preimage_univ,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at he
  exact he.symm

end Bolza.ThinPartCellPartition
