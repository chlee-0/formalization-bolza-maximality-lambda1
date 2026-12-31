/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Algebra.ContinuousAffineMap
import Bolza.ThinPartCellSegments

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyClipSegments

open Set Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- A closed convex set clips an affine segment to another segment whenever
they meet. The resulting endpoints are points of the original clip. -/
theorem inter_segment_eq_segment {K : Set E} (hc : IsClosed K) (hv : Convex ℝ K)
    (p q : E) (hne : (K ∩ segment ℝ p q).Nonempty) :
    ∃ u ∈ K ∩ segment ℝ p q, ∃ v ∈ K ∩ segment ℝ p q,
      K ∩ segment ℝ p q = segment ℝ u v := by
  let f : ℝ →ᵃ[ℝ] E := AffineMap.lineMap p q
  have hf : Continuous f := (ContinuousAffineMap.lineMap (R := ℝ) p q).continuous
  let T : Set ℝ := Icc 0 1 ∩ f ⁻¹' K
  have hseg : segment ℝ p q = f '' Icc 0 1 := segment_eq_image_lineMap ℝ p q
  have he : f '' T = K ∩ segment ℝ p q := by
    rw [hseg]
    ext z
    constructor
    · rintro ⟨t, ⟨ht, hK⟩, rfl⟩
      exact ⟨hK, mem_image_of_mem f ht⟩
    · rintro ⟨hK, t, ht, rfl⟩
      exact ⟨t, ⟨ht, hK⟩, rfl⟩
  have hn : T.Nonempty := by
    obtain ⟨z, hz⟩ := hne
    obtain ⟨t, ht, _⟩ := (show z ∈ f '' T from he.symm ▸ hz)
    exact ⟨t, ht⟩
  obtain ⟨a, b, hab, hT⟩ := ThinPartCellSegments.compact_convex_interval T
    (isCompact_Icc.inter_right (hc.preimage hf)) ((convex_Icc 0 1).inter (Convex.affine_preimage f hv)) hn
  have ha : f a ∈ K ∩ segment ℝ p q := he ▸ mem_image_of_mem f (hT.symm ▸ left_mem_Icc.mpr hab)
  have hb : f b ∈ K ∩ segment ℝ p q := he ▸ mem_image_of_mem f (hT.symm ▸ right_mem_Icc.mpr hab)
  refine ⟨f a, ha, f b, hb, ?_⟩
  rw [← he, hT, ← segment_eq_Icc hab, image_segment]

/-- The nonempty clips of finitely many segments can be indexed by a
finite set of endpoint pairs. Point clips are allowed. -/
theorem exists_clipped_segments {ι : Type*} [Finite ι] {K : Set E}
    (hc : IsClosed K) (hv : Convex ℝ K) (p q : ι → E) :
    ∃ B : Set (E × E), B.Finite ∧
      (⋃ i, K ∩ segment ℝ (p i) (q i)) = ⋃ b : B, segment ℝ b.val.1 b.val.2 := by
  classical
  let J := {i : ι // (K ∩ segment ℝ (p i) (q i)).Nonempty}
  choose u hu v hv' he using fun i : J => inter_segment_eq_segment hc hv (p i.val) (q i.val) i.property
  let b (i : J) : E × E := (u i, v i)
  refine ⟨range b, finite_range b, ?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    let j : J := ⟨i, ⟨z, hi⟩⟩
    exact mem_iUnion.mpr ⟨⟨b j, mem_range_self j⟩, he j ▸ hi⟩
  · intro hz
    obtain ⟨⟨w, ⟨i, rfl⟩⟩, hw⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨i.val, (he i).symm ▸ hw⟩

end Bolza.PaperSkeleton.BersDraft.CutTopologyClipSegments
