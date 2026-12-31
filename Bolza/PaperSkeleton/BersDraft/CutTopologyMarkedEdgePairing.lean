/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyMarkedCellRefinement
public import Bolza.PaperSkeleton.BersDraft.CutTopologyPairedSpokes

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyMarkedEdgePairing

open Set Topology Model Geodesics
open CutTopologyCuffAxes CutTopologyPolygonBoundary CutTopologyMarkedCellRefinement CutTopologyPairedSpokes
open ThinPartNativeHalfspaces ThinPartBisectorMeasure ThinPartFanTriangles ThinPartFanMeasure
open scoped UpperHalfPlane

private theorem open_spoke_eq_sdiff {u v : ℍ} (hne : u ≠ v) :
    coordinates ⁻¹' openSegment ℝ (coordinates u) (coordinates v) = spoke u v \ {u, v} := by
  have h := coordinates_injective.ne hne
  ext w
  constructor
  · intro hw
    have ho : coordinates w ∈ openSegment ℝ (coordinates u) (coordinates v) := hw
    refine ⟨(spoke_mem_iff _ _ _).mpr (openSegment_subset_segment ℝ _ _ ho), ?_⟩
    intro hend
    simp only [mem_insert_iff, mem_singleton_iff] at hend
    rcases hend with rfl | rfl
    · exact h (left_mem_openSegment_iff.mp ho)
    · exact h (right_mem_openSegment_iff.mp ho)
  · rintro ⟨hw, hn⟩
    have hwu : w ≠ u := fun he => hn (mem_insert_iff.mpr (Or.inl he))
    have hwv : w ≠ v := fun he => hn (mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr he)))
    exact mem_openSegment_of_ne_left_right (coordinates_injective.ne (Ne.symm hwu))
      (coordinates_injective.ne (Ne.symm hwv)) ((spoke_mem_iff _ _ _).mp hw)

/-- The deck pairing transports the open geometric interval of any
nondegenerate spoke in a closed overlap. -/
theorem paired_open_spoke (X : Surface) (x : ℍ) (g : X.group) (hg : g ≠ 1)
    {u v : ℍ} (hu : u ∈ cellOverlap X.group x g) (hv : v ∈ cellOverlap X.group x g) (hn : u ≠ v) :
    (g : ℍ ≃ᵢ ℍ).symm '' (coordinates ⁻¹' openSegment ℝ (coordinates u) (coordinates v)) =
      coordinates ⁻¹' openSegment ℝ (coordinates ((g : ℍ ≃ᵢ ℍ).symm u))
        (coordinates ((g : ℍ ≃ᵢ ℍ).symm v)) := by
  let e := (g : ℍ ≃ᵢ ℍ).symm
  change e '' (coordinates ⁻¹' openSegment ℝ (coordinates u) (coordinates v)) =
    coordinates ⁻¹' openSegment ℝ (coordinates (e u)) (coordinates (e v))
  rw [open_spoke_eq_sdiff hn, open_spoke_eq_sdiff (e.injective.ne hn),
    Set.image_sdiff e.injective, overlap_spoke_paired X x g hg hu hv, image_pair]

/-- Once both boundary copies of a spoke lie on the prescribed frontiers,
paired marks send a marked base segment to a marked base segment. -/
theorem markedSegment_paired {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffAxes c}
    {x z₁ z₂ : ℍ} {W : Set ℍ} (g : X.group) (hg : g ≠ 1)
    {u v : ℍ} (hu : u ∈ cellOverlap X.group x g) (hv : v ∈ cellOverlap X.group x g)
    (hpair : (g : ℍ ≃ᵢ ℍ).symm '' (W ∩ cellOverlap X.group x g) = W ∩ cellOverlap X.group x g⁻¹)
    (hmark : (coordinates u, coordinates v) ∈ markedSegments (coordinates '' W) (weakRegion A x z₁))
    (hfront : segment ℝ (coordinates ((g : ℍ ≃ᵢ ℍ).symm u)) (coordinates ((g : ℍ ≃ᵢ ℍ).symm v)) ⊆
      frontier (weakRegion A x z₂)) :
    (coordinates ((g : ℍ ≃ᵢ ℍ).symm u), coordinates ((g : ℍ ≃ᵢ ℍ).symm v)) ∈
      markedSegments (coordinates '' W) (weakRegion A x z₂) := by
  let e := (g : ℍ ≃ᵢ ℍ).symm
  obtain ⟨huW, hvW, hn, _, hgap⟩ := hmark
  have hne : u ≠ v := fun he => hn (congrArg coordinates he)
  have hmem (w : ℍ) (hw : coordinates w ∈ coordinates '' W) : w ∈ W := by
    obtain ⟨p, hp, hpw⟩ := hw
    exact coordinates_injective hpw ▸ hp
  have hmap (w : ℍ) (hw : w ∈ W) (hs : w ∈ cellOverlap X.group x g) :
      e w ∈ W ∩ cellOverlap X.group x g⁻¹ := hpair ▸ mem_image_of_mem e ⟨hw, hs⟩
  refine ⟨mem_image_of_mem coordinates (hmap u (hmem u huW) hu).1,
    mem_image_of_mem coordinates (hmap v (hmem v hvW) hv).1, coordinates_injective.ne (e.injective.ne hne),
    hfront, ?_⟩
  apply Set.disjoint_left.mpr
  rintro _ ⟨w, hwW, rfl⟩ hw
  have hopen := paired_open_spoke X x g hg hu hv hne
  have hw' : w ∈ e '' (coordinates ⁻¹' openSegment ℝ (coordinates u) (coordinates v)) := hopen.symm ▸ hw
  obtain ⟨p, hp, rfl⟩ := hw'
  have hpSeg : p ∈ spoke u v := (spoke_mem_iff _ _ _).mpr (openSegment_subset_segment ℝ _ _ hp)
  have hpE := overlap_spoke_subset X.group x g u v hu hv hpSeg
  have heE : e p ∈ cellOverlap X.group x g⁻¹ := (cellOverlap_paired X.group x g) ▸ mem_image_of_mem e hpE
  have hpW : p ∈ W := by
    obtain ⟨q, hq, heq⟩ := (show e p ∈ e '' (W ∩ cellOverlap X.group x g) from hpair.symm ▸ ⟨hwW, heE⟩)
    exact e.injective heq ▸ hq.1
  exact Set.disjoint_left.mp hgap (mem_image_of_mem coordinates hpW) hp

end Bolza.PaperSkeleton.BersDraft.CutTopologyMarkedEdgePairing
