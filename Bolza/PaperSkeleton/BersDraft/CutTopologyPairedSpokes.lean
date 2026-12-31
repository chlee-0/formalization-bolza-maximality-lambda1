/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologySideSubdivision
import Bolza.PaperSkeleton.BersDraft.CutTopologyMarkedIntervals
import Mathlib.Analysis.Convex.Between

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyPairedSpokes

open Set Topology Model Geodesics
open ThinPartNativeHalfspaces ThinPartBisectorMeasure ThinPartSideInterior
open ThinPartFanMeasure ThinPartFanTriangles
open CutTopologyCuffAxes CutTopologySideEndpointMarks CutTopologySideSubdivision
open CutTopologySynchronizedMarks CutTopologyMarkedIntervals
open scoped UpperHalfPlane

private theorem ordered_parameter_mem_iff (G : ℝ → ℍ) (hG : Isometry G)
    (hord : ∀ u t v : ℝ, u < t → t < v →
      coordinates (G t) ∈ openSegment ℝ (coordinates (G u)) (coordinates (G v)))
    {u v t : ℝ} (huv : u ≤ v) :
    coordinates (G t) ∈ segment ℝ (coordinates (G u)) (coordinates (G v)) ↔ t ∈ Icc u v := by
  rcases eq_or_lt_of_le huv with he | huv
  · subst v
    simp only [segment_same, Icc_self, mem_singleton_iff]
    exact ⟨fun h => hG.injective (coordinates_injective h), fun h => congrArg (coordinates ∘ G) h⟩
  have hs (a b c : ℝ) (hab : a < b) (hbc : b < c) :
      Sbtw ℝ (coordinates (G a)) (coordinates (G b)) (coordinates (G c)) :=
    ⟨mem_segment_iff_wbtw.mp (openSegment_subset_segment ℝ _ _ (hord a b c hab hbc)),
      coordinates_injective.ne (hG.injective.ne hab.ne.symm),
      coordinates_injective.ne (hG.injective.ne hbc.ne)⟩
  constructor
  · intro ht
    have hw := mem_segment_iff_wbtw.mp ht
    constructor
    · by_contra! hn
      exact (hs t u v hn huv).not_swap_left hw
    · by_contra! hn
      exact (hs u v t huv hn).not_swap_right hw
  · intro ht
    by_cases hu : t = u
    · rw [hu]
      exact left_mem_segment ℝ _ _
    by_cases hv : t = v
    · rw [hv]
      exact right_mem_segment ℝ _ _
    exact openSegment_subset_segment ℝ _ _ (hord u t v (lt_of_le_of_ne ht.1 (Ne.symm hu))
      (lt_of_le_of_ne ht.2 hv))

private theorem parameter_mem_iff_dist_add (G : ℝ → ℍ) (hG : Isometry G)
    (hord : ∀ u t v : ℝ, u < t → t < v →
      coordinates (G t) ∈ openSegment ℝ (coordinates (G u)) (coordinates (G v)))
    (u v t : ℝ) :
    coordinates (G t) ∈ segment ℝ (coordinates (G u)) (coordinates (G v)) ↔
      dist (G u) (G t) + dist (G t) (G v) = dist (G u) (G v) := by
  have step {a b : ℝ} (hab : a ≤ b) :
      coordinates (G t) ∈ segment ℝ (coordinates (G a)) (coordinates (G b)) ↔
        dist a t + dist t b = dist a b :=
    (ordered_parameter_mem_iff G hG hord hab).trans
      ⟨dist_add_of_mem_Icc, mem_Icc_of_dist_add hab⟩
  simp only [hG.dist_eq]
  rcases le_total u v with huv | hvu
  · exact step huv
  · have h := step hvu
    rw [segment_symm ℝ (coordinates (G v)) (coordinates (G u)),
      dist_comm v t, dist_comm t u, dist_comm v u, add_comm (dist t v) (dist u t)] at h
    exact h

/-- Distance-additive intervals on actual Dirichlet overlaps are exactly
the coordinate spokes used in the polygon mesh. -/
theorem overlap_metricInterval_eq_spoke (X : Surface) (x : ℍ) (g : X.group) (hg : g ≠ 1)
    {u v : ℍ} (hu : u ∈ cellOverlap X.group x g) (hv : v ∈ cellOverlap X.group x g) :
    markedMetricInterval x g u v = spoke u v := by
  letI compactQuotient : CompactSpace (ThinPartEmbeddedCollar.Ambient X.group) :=
    X.quotient.symm.compactSpace
  obtain ⟨G, _, _, hG, _, _, _, _, he, _, _, _, hord⟩ :=
    overlap_ordered_interval X.group X.disjoint x g hg ⟨u, hu⟩
  have hspoke := overlap_spoke_subset X.group x g u v hu hv
  obtain ⟨a, _, rfl⟩ := he ▸ hu
  obtain ⟨b, _, rfl⟩ := he ▸ hv
  refine Set.Subset.antisymm ?_ ?_
  · rintro w ⟨hw, hd⟩
    obtain ⟨t, _, rfl⟩ := he ▸ hw
    exact (spoke_mem_iff _ _ _).mpr ((parameter_mem_iff_dist_add G hG hord a b t).mpr hd)
  · intro w hw
    have hw' := hspoke hw
    obtain ⟨t, _, rfl⟩ := he ▸ hw'
    exact ⟨hw', (parameter_mem_iff_dist_add G hG hord a b t).mp ((spoke_mem_iff _ _ _).mp hw)⟩

/-- Side pairing carries the actual geometric spoke to the spoke between
the transported endpoints of the paired overlap. -/
theorem overlap_spoke_paired (X : Surface) (x : ℍ) (g : X.group) (hg : g ≠ 1)
    {u v : ℍ} (hu : u ∈ cellOverlap X.group x g) (hv : v ∈ cellOverlap X.group x g) :
    (g : ℍ ≃ᵢ ℍ).symm '' spoke u v = spoke ((g : ℍ ≃ᵢ ℍ).symm u) ((g : ℍ ≃ᵢ ℍ).symm v) := by
  let e := (g : ℍ ≃ᵢ ℍ).symm
  change e '' spoke u v = spoke (e u) (e v)
  have he : e '' cellOverlap X.group x g = cellOverlap X.group x g⁻¹ :=
    cellOverlap_paired X.group x g
  have hu' : e u ∈ cellOverlap X.group x g⁻¹ := he ▸ mem_image_of_mem e hu
  have hv' : e v ∈ cellOverlap X.group x g⁻¹ := he ▸ mem_image_of_mem e hv
  have hg' : g⁻¹ ≠ 1 := fun h => hg (inv_eq_one.mp h)
  rw [← overlap_metricInterval_eq_spoke X x g hg hu hv, markedMetricInterval_paired]
  exact overlap_metricInterval_eq_spoke X x g⁻¹ hg' hu' hv'

/-- The inside of a spoke between consecutive side marks contains no
marked point on that side. -/
theorem consecutive_spoke_open_no_marks {X : Surface} {c : Fin 3 → SimpleGeodesic X}
    {A : CuffAxes c} {x : ℍ} (M : SideEndpointMarks A x) {g : X.group} (hg : g ≠ 1)
    {u v : ℍ} (h : Consecutive (M.marks g) u v) :
    Disjoint (coordinates '' M.marks g) (openSegment ℝ (coordinates u) (coordinates v)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨w, hw, rfl⟩ hseg
  have hspoke : w ∈ spoke u v := (spoke_mem_iff _ _ _).mpr (openSegment_subset_segment ℝ _ _ hseg)
  have he := overlap_metricInterval_eq_spoke X x g hg (M.subset g h.1) (M.subset g h.2.1)
  have hdist : w ∈ markedMetricInterval x g u v := he.symm ▸ hspoke
  have hne := coordinates_injective.ne h.2.2.1
  have hline := AffineMap.lineMap_injective ℝ hne
  rw [openSegment_eq_image_lineMap] at hseg
  obtain ⟨t, ht, hcoord⟩ := hseg
  rcases h.2.2.2 w hw hdist.2 with hw' | hw'
  · have ht0 : t = 0 := hline (hcoord.trans (by rw [hw', AffineMap.lineMap_apply_zero]))
    exact ht.1.ne' ht0
  · have ht1 : t = 1 := hline (hcoord.trans (by rw [hw', AffineMap.lineMap_apply_one]))
    exact ht.2.ne ht1

end Bolza.PaperSkeleton.BersDraft.CutTopologyPairedSpokes
