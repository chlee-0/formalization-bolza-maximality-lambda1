/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologySignedTubeExtension
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistSignedNeighborhood

open Set Filter Topology Model Geodesics
open CutTopologyCuffCylinder CutTopologyCutCore CutTopologyHalfPatches
open CutTopologySignedTubeExtension CutTopologySignedEdgeCopies CutTopologyTruncation

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}

private def signedRadial (b : Bool) : Set Radial :=
  {r | 0 < signedValue b r.val}

@[no_expose] def signedOpenHalf (D : CuffCollars c) (a : Fin 3 × Bool) : Set X.carrier :=
  ambientChart D a.1 '' (signedRadial a.2 ×ˢ (univ : Set UnitAddCircle))

theorem mem_signedOpenHalf_of_tubeRadius (D : CuffCollars c) (a : Fin 3 × Bool)
    (y : D.tube a.1) (hy : 0 < signedValue a.2 (tubeRadius D a.1 y)) :
    y.val ∈ signedOpenHalf D a :=
  ⟨(D.chart a.1).symm y, ⟨hy, mem_univ _⟩,
    congrArg Subtype.val ((D.chart a.1).apply_symm_apply y)⟩

theorem signedOpenHalf_subset_offCuff (D : CuffCollars c) (a : Fin 3 × Bool) :
    signedOpenHalf D a ⊆ cuffComplement c := by
  rintro _ ⟨p, hp, rfl⟩ hc
  change ambientChart D a.1 p ∈ ⋃ j, range (c j).path at hc
  obtain ⟨j, hj⟩ := mem_iUnion.mp hc
  by_cases hij : a.1 = j
  · have hj' : ambientChart D a.1 p ∈ range (c a.1).path := hij.symm ▸ hj
    have hzero := (tubeRadius_eq_zero_iff D a.1 (D.chart a.1 p)).mpr hj'
    change ((D.chart a.1).symm (D.chart a.1 p)).1.val = 0 at hzero
    rw [(D.chart a.1).symm_apply_apply] at hzero
    have hpos : 0 < signedValue a.2 p.1.val := hp.1
    cases hs : a.2 <;> simp [signedValue, hs, hzero] at hpos
  · exact Set.disjoint_left.mp (D.disjointTube hij) (D.chart a.1 p).property
      (cuff_subset_tube D j hj)

private theorem circle_locallyConnected : LocallyConnectedSpace UnitAddCircle := by
  have hq : IsOpenQuotientMap (fun r : ℝ => (r : UnitAddCircle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  exact hq.isQuotientMap.isCoinducing.locallyConnectedSpace

private theorem signedRadial_part_connected (b : Bool) {l r : ℝ}
    (hR : Ioo l r ⊆ Radial) :
    IsPreconnected (((Subtype.val : Radial → ℝ) ⁻¹' Ioo l r) ∩ signedRadial b) := by
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  let H : Set ℝ := if b then Ioi 0 else Iio 0
  have he :
      (Subtype.val : Radial → ℝ) '' (((Subtype.val : Radial → ℝ) ⁻¹' Ioo l r) ∩ signedRadial b) =
        Ioo l r ∩ H := by
    have hsign : signedRadial b = (Subtype.val : Radial → ℝ) ⁻¹' H := by
      cases b <;> ext t <;> simp [H, signedRadial, signedValue, mem_Iio, mem_Ioi]
    rw [hsign, ← preimage_inter, image_preimage_eq_of_subset]
    rintro t ⟨ht, _⟩
    exact ⟨⟨t, hR ht⟩, rfl⟩
  rw [he]
  have hH : Convex ℝ H := by
    cases b
    · exact convex_Iio 0
    · exact convex_Ioi 0
  exact ((convex_Ioo l r).inter hH).isPreconnected

private theorem signedRadial_part_nonempty (b : Bool) {l r : ℝ}
    (hl : l < 0) (hr : 0 < r) (hR : Ioo l r ⊆ Radial) :
    (((Subtype.val : Radial → ℝ) ⁻¹' Ioo l r) ∩ signedRadial b).Nonempty := by
  cases b
  · have h : l / 2 ∈ Ioo l r := ⟨by linarith, by linarith⟩
    refine ⟨⟨l / 2, hR h⟩, h, ?_⟩
    change 0 < -(l / 2)
    linarith
  · have h : r / 2 ∈ Ioo l r := ⟨by linarith, by linarith⟩
    refine ⟨⟨r / 2, hR h⟩, h, ?_⟩
    change 0 < r / 2
    linarith

/-- Near a cuff, its specified strict half has nonempty preconnected
intersections with a basis of open collar neighborhoods. -/
theorem exists_signed_neighborhood (D : CuffCollars c) (a : Fin 3 × Bool)
    {y : X.carrier} (hy : y ∈ range (c a.1).path) {V : Set X.carrier} (hV : V ∈ 𝓝 y) :
    ∃ U : Set X.carrier, IsOpen U ∧ y ∈ U ∧ U ⊆ V ∧
      IsPreconnected (U ∩ signedOpenHalf D a) ∧ (U ∩ signedOpenHalf D a).Nonempty := by
  letI localCircle : LocallyConnectedSpace UnitAddCircle := circle_locallyConnected
  rw [← D.coreTrace a.1] at hy
  obtain ⟨θ, rfl⟩ := hy
  let F := ambientChart D a.1
  have hF := ambientChart_openEmbedding D a.1
  have hpre : F ⁻¹' V ∈ 𝓝 (CutTopologyCuffCylinder.center, θ) :=
    hF.continuous.continuousAt.preimage_mem_nhds hV
  obtain ⟨S, hS, T, hT, hST⟩ := mem_nhds_prod_iff.mp hpre
  have hReal : (Subtype.val : Radial → ℝ) '' S ∈ 𝓝 (0 : ℝ) :=
    (show IsOpen Radial from isOpen_Ioo).isOpenMap_subtypeVal.image_mem_nhds hS
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hReal
  let J := (Subtype.val : Radial → ℝ) ⁻¹' Ioo l r
  have hJ : J ⊆ S := by
    intro t ht
    obtain ⟨u, hu, he⟩ := hsub ht
    exact Subtype.val_injective he ▸ hu
  have hR : Ioo l r ⊆ Radial := by
    intro t ht
    obtain ⟨u, _, rfl⟩ := hsub ht
    exact u.property
  obtain ⟨W, hWT, hW, hθ, hconn⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp localCircle θ T hT
  let U := F '' (J ×ˢ W)
  have hU : U ∩ signedOpenHalf D a = F '' ((J ∩ signedRadial a.2) ×ˢ W) := by
    change (F '' (J ×ˢ W)) ∩ (F '' (signedRadial a.2 ×ˢ univ)) = _
    rw [← image_inter hF.injective]
    congr 1
    ext p
    simp only [mem_inter_iff, mem_prod, mem_univ, and_true]
    tauto
  refine ⟨U, hF.isOpenMap _ ((isOpen_Ioo.preimage continuous_subtypeVal).prod hW),
    mem_image_of_mem F ⟨⟨hl, hr⟩, hθ⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hST ⟨hJ hp.1, hWT hp.2⟩
  · rw [hU]
    exact ((signedRadial_part_connected a.2 hR).prod hconn.isPreconnected).image F
      hF.continuous.continuousOn
  · rw [hU]
    obtain ⟨t, ht⟩ := signedRadial_part_nonempty a.2 hl hr hR
    exact ⟨F (t, θ), (t, θ), ⟨ht, hθ⟩, rfl⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistSignedNeighborhood
