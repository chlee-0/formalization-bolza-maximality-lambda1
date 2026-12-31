/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologySideEndpointMarks
public import Bolza.ThinPartFanTriangles
import Bolza.PaperSkeleton.BersDraft.CutTopologyMarkedIntervals

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologySideSubdivision

open Set Topology Model Geodesics
open ThinPartNativeHalfspaces ThinPartBisectorMeasure ThinPartBisectorIntersections
open ThinPartCellSides ThinPartSideInterior ThinPartFanMeasure ThinPartFanTriangles
open CutTopologyCuffAxes CutTopologySideEndpointMarks
open CutTopologySynchronizedMarks CutTopologyMarkedIntervals
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffAxes c} {x : ℍ}

private theorem exists_marked_side_model (M : SideEndpointMarks A x) (g : sides X.group x) :
    ∃ (G : ℝ → ℍ) (a b : ℝ), Isometry G ∧ a < b ∧
      cellOverlap X.group x g.val = G '' Icc a b ∧
      G a ∈ M.marks g.val ∧ G b ∈ M.marks g.val ∧
      (∀ s r t : ℝ, s < r → r < t →
        coordinates (G r) ∈ openSegment ℝ (coordinates (G s)) (coordinates (G t))) := by
  letI compactQuotient : CompactSpace (ThinPartEmbeddedCollar.Ambient X.group) :=
    X.quotient.symm.compactSpace
  obtain ⟨hg, p, q, hp, hq, hpq⟩ := g.property
  obtain ⟨G, a, b, hG, _, _, hab, _, he, _, _, hJ, hord⟩ :=
    overlap_ordered_interval X.group X.disjoint x g.val hg ⟨p, hp⟩
  have hne : a ≠ b := by
    intro h
    have hs : cellOverlap X.group x g.val = {G b} := by
      simpa only [h, Icc_self, image_singleton] using he
    rw [hs, mem_singleton_iff] at hp hq
    exact hpq (hp.trans hq.symm)
  have hmarks := M.junctions_mem g.val
  rw [hJ] at hmarks
  exact ⟨G, a, b, hG, lt_of_le_of_ne hab hne, he, hmarks (by simp),
    hmarks (by simp), hord⟩

private theorem marked_bracket_on_side (M : SideEndpointMarks A x) (g : sides X.group x)
    {z : ℍ} (hz : z ∈ cellOverlap X.group x g.val) :
    ∃ u v : ℍ, Consecutive (M.marks g.val) u v ∧ z ∈ spoke u v ∧
      dist u z + dist z v = dist u v := by
  obtain ⟨G, a, b, hG, hab, hside, ha, hb, hord⟩ := exists_marked_side_model M g
  obtain ⟨t, ht, rfl⟩ := hside ▸ hz
  let P := G ⁻¹' M.marks g.val
  have hP : P.Finite := (M.finite g.val).preimage hG.injective.injOn
  obtain ⟨u, hu, v, hv, huv, htuv, hgap⟩ := exists_consecutive_bracket P hP ha hb hab ht
  refine ⟨G u, G v, ⟨hu, hv, hG.injective.ne huv.ne, ?_⟩, ?_, ?_⟩
  · intro w hw hdist
    have hwside := M.subset g.val hw
    obtain ⟨r, _, rfl⟩ := hside ▸ hwside
    simp only [hG.dist_eq] at hdist
    have hr := mem_Icc_of_dist_add huv.le hdist
    by_cases hru : r = u
    · exact Or.inl (congrArg G hru)
    by_cases hrv : r = v
    · exact Or.inr (congrArg G hrv)
    have hmid : r ∈ Ioo u v :=
      ⟨lt_of_le_of_ne hr.1 (Ne.symm hru), lt_of_le_of_ne hr.2 hrv⟩
    exact (Set.disjoint_left.mp hgap (show r ∈ P from hw) hmid).elim
  · apply (spoke_mem_iff _ _ _).mpr
    by_cases htu : t = u
    · rw [htu]
      exact left_mem_segment _ _ _
    by_cases htv : t = v
    · rw [htv]
      exact right_mem_segment _ _ _
    exact openSegment_subset_segment _ _ _ (hord u t v
      (lt_of_le_of_ne htuv.1 (Ne.symm htu)) (lt_of_le_of_ne htuv.2 htv))
  · simpa only [hG.dist_eq] using dist_add_of_mem_Icc htuv

/-- The finite family of directed consecutive endpoint pairs on a side. -/
def sideIntervals (M : SideEndpointMarks A x) (g : X.group) : Set (ℍ × ℍ) :=
  {p | Consecutive (M.marks g) p.1 p.2}

theorem sideIntervals_finite (M : SideEndpointMarks A x) (g : X.group) :
    (sideIntervals M g).Finite :=
  ((M.finite g).prod (M.finite g)).subset fun _ hp => ⟨hp.1, hp.2.1⟩

/-- Every genuine side is exhausted by native spokes between consecutive
marks, including its two original endpoints. -/
theorem side_eq_iUnion_markedSpokes (M : SideEndpointMarks A x) (g : sides X.group x) :
    cellOverlap X.group x g.val =
      ⋃ p : sideIntervals M g.val, spoke p.val.1 p.val.2 := by
  refine Set.Subset.antisymm ?_ ?_
  · intro z hz
    obtain ⟨u, v, hc, hs, _⟩ := marked_bracket_on_side M g hz
    exact mem_iUnion.mpr ⟨⟨(u, v), hc⟩, hs⟩
  · apply iUnion_subset
    intro p
    exact overlap_spoke_subset X.group x g.val _ _
      (M.subset g.val p.property.1) (M.subset g.val p.property.2.1)

/-- The metric form of a marked closed interval, convenient for side pairing. -/
def markedMetricInterval (x : ℍ) (g : X.group) (u v : ℍ) : Set ℍ :=
  {z ∈ cellOverlap X.group x g | dist u z + dist z v = dist u v}

theorem side_eq_iUnion_markedMetric (M : SideEndpointMarks A x) (g : sides X.group x) :
    cellOverlap X.group x g.val =
      ⋃ p : sideIntervals M g.val, markedMetricInterval x g.val p.val.1 p.val.2 := by
  refine Set.Subset.antisymm ?_ ?_
  · intro z hz
    obtain ⟨u, v, hc, _, hm⟩ := marked_bracket_on_side M g hz
    exact mem_iUnion.mpr ⟨⟨(u, v), hc⟩, hz, hm⟩
  · apply iUnion_subset
    intro p z hz
    exact hz.1

theorem markedMetricInterval_paired (X : Surface) (x : ℍ) (g : X.group) (u v : ℍ) :
    (g : ℍ ≃ᵢ ℍ).symm '' markedMetricInterval x g u v =
      markedMetricInterval x g⁻¹ ((g : ℍ ≃ᵢ ℍ).symm u) ((g : ℍ ≃ᵢ ℍ).symm v) := by
  let e := (g : ℍ ≃ᵢ ℍ).symm
  change e '' markedMetricInterval x g u v = markedMetricInterval x g⁻¹ (e u) (e v)
  have he : e '' cellOverlap X.group x g = cellOverlap X.group x g⁻¹ :=
    cellOverlap_paired X.group x g
  have hdist (w : ℍ) :
      (dist (e u) (e w) + dist (e w) (e v) = dist (e u) (e v)) ↔
        (dist u w + dist w v = dist u v) := by
    simp only [e.dist_eq]
  ext z
  constructor
  · rintro ⟨w, ⟨hw, hd⟩, rfl⟩
    exact ⟨he ▸ mem_image_of_mem e hw, (hdist w).mpr hd⟩
  · rintro ⟨hz, hd⟩
    obtain ⟨w, hw, rfl⟩ := he.symm ▸ hz
    exact ⟨w, ⟨hw, (hdist w).mp hd⟩, rfl⟩

/-- The entire original boundary is built from its junctions and the
subdivided genuine sides. -/
theorem cell_frontier_eq_marked (M : SideEndpointMarks A x) :
    frontier (ThinPartNativeDirichlet.cell X.group x) =
      junctions X.group x ∪
        ⋃ g : sides X.group x, ⋃ p : sideIntervals M g.val, spoke p.val.1 p.val.2 := by
  letI compactQuotient : CompactSpace (ThinPartEmbeddedCollar.Ambient X.group) :=
    X.quotient.symm.compactSpace
  have hfront := frontier_decomposition X.group X.disjoint x
  refine Set.Subset.antisymm ?_ ?_
  · intro z hz
    rw [hfront] at hz
    rcases hz with hj | hs
    · exact Or.inl hj
    · obtain ⟨g, hg⟩ := mem_iUnion.mp hs
      obtain ⟨hside, hzside⟩ := mem_iUnion.mp hg
      exact Or.inr (mem_iUnion.mpr ⟨⟨g, hside⟩,
        side_eq_iUnion_markedSpokes M ⟨g, hside⟩ ▸ hzside.1⟩)
  · apply union_subset
    · rw [hfront]
      exact subset_union_left
    · apply iUnion_subset
      intro g
      rw [← side_eq_iUnion_markedSpokes M g]
      exact overlap_subset_frontier X.group X.disjoint x g.val g.property.1

end Bolza.PaperSkeleton.BersDraft.CutTopologySideSubdivision
