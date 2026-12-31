/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedHalfTubes
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCollarNeighborhood

open Set Filter Topology Model Geodesics
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedBands TorusTwoHoledCutIndexedHalfTubes
open CutTopologyCuffCylinder (Radial)

private theorem real_side_preconnected (l r : ℝ) (hR : Ioo l r ⊆ Radial) (b : Bool) :
    IsPreconnected ((Subtype.val : Radial → ℝ) ⁻¹'
      (Ioo l r ∩ (if b then Ioi 0 else Iio 0))) := by
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  rw [image_preimage_eq_of_subset]
  · have hH : Convex ℝ (if b then Ioi (0 : ℝ) else Iio 0) := by
      cases b
      · exact convex_Iio 0
      · exact convex_Ioi 0
    exact ((convex_Ioo l r).inter hH).isPreconnected
  · rintro t ⟨ht, _⟩
    exact ⟨⟨t, hR ht⟩, rfl⟩

private theorem raw_point_mem_half {X : Surface} {β : SimpleGeodesic X}
    (A : Collars (fun _ : Fin 1 => β)) {v : Radial × UnitAddCircle} {b : Bool}
    (hv : v.1.val ∈ (if b then Ioi 0 else Iio 0)) :
    ambientChart A 0 v ∈ range (halfMap A (le_rfl : (0 : ℝ) ≤ 0) (0, b)) := by
  have hn : v.1.val ≠ 0 := by
    cases b
    · exact hv.ne
    · exact hv.ne'
  obtain ⟨d, q, hq⟩ := halfMap_exists A (le_rfl : (0 : ℝ) ≤ 0) 0 v (abs_pos.mpr hn)
  have hqd : d = b := by
    have he : CutTopologyHalfPatches.signedValue d q.1.val = v.1.val :=
      congrArg (fun u : Radial × UnitAddCircle => u.1.val)
        ((ambientChart_openEmbedding A (0 : Fin 1)).injective hq)
    have hpos : 0 < q.1.val := q.1.property.1
    cases b <;> cases d <;> try rfl
    · change v.1.val < 0 at hv
      change q.1.val = v.1.val at he
      linarith only [hv, he, hpos]
    · change 0 < v.1.val at hv
      change -q.1.val = v.1.val at he
      linarith only [hv, he, hpos]
  exact ⟨q, hqd ▸ hq⟩

/-- A neighborhood of a point of the core can be shrunk to a single
collar box with two preconnected open halves. -/
theorem exists_collar_neighborhood {X : Surface} {β : SimpleGeodesic X}
    (A : Collars (fun _ : Fin 1 => β)) {y : X.carrier} (hy : y ∈ range β.path)
    {V : Set X.carrier} (hV : V ∈ 𝓝 y) :
    ∃ (U : Set X.carrier) (H : Bool → Set X.carrier),
      IsOpen U ∧ y ∈ U ∧ U ⊆ V ∧
      (∀ b, IsPreconnected (H b)) ∧
      (∀ b, H b ⊆ U ∩ range (halfMap A (le_rfl : (0 : ℝ) ≤ 0) (0, b))) ∧
      U ⊆ range β.path ∪ (H false ∪ H true) := by
  let F := ambientChart A (0 : Fin 1)
  have hF : IsOpenEmbedding F := ambientChart_openEmbedding A (0 : Fin 1)
  have htrace : range (fun θ : UnitAddCircle => F (CutTopologyCuffCylinder.center, θ)) =
      range β.path := A.centerTrace 0
  obtain ⟨θ, hθ⟩ := htrace.symm ▸ hy
  have hθ' : F (CutTopologyCuffCylinder.center, θ) = y := hθ
  letI localCircle : LocallyConnectedSpace UnitAddCircle :=
    (QuotientAddGroup.isOpenQuotientMap_mk :
      IsOpenQuotientMap (fun t : ℝ => (t : UnitAddCircle))).isQuotientMap.isCoinducing.locallyConnectedSpace
  have hpre : F ⁻¹' V ∈ 𝓝 (CutTopologyCuffCylinder.center, θ) :=
    hF.continuous.continuousAt.preimage_mem_nhds (show V ∈ 𝓝 (F (CutTopologyCuffCylinder.center, θ)) by
      rwa [hθ'])
  obtain ⟨S, hS, T, hT, hST⟩ := mem_nhds_prod_iff.mp hpre
  have hR : (Subtype.val : Radial → ℝ) '' S ∈ 𝓝 (0 : ℝ) :=
    (show IsOpen Radial from isOpen_Ioo).isOpenMap_subtypeVal.image_mem_nhds hS
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hR
  have hRad : Ioo l r ⊆ Radial := by
    intro t ht
    obtain ⟨v, _, rfl⟩ := hsub ht
    exact v.property
  have hRS : (Subtype.val : Radial → ℝ) ⁻¹' Ioo l r ⊆ S := by
    intro t ht
    obtain ⟨v, hv, he⟩ := hsub ht
    exact Subtype.val_injective he ▸ hv
  obtain ⟨W, hWT, hW, hθW, hcW⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp localCircle θ T hT
  let J := (Subtype.val : Radial → ℝ) ⁻¹' Ioo l r
  let U := F '' (J ×ˢ W)
  let H (b : Bool) :=
    F '' (((Subtype.val : Radial → ℝ) ⁻¹' (Ioo l r ∩ (if b then Ioi 0 else Iio 0))) ×ˢ W)
  refine ⟨U, H, hF.isOpenMap _ ((isOpen_Ioo.preimage continuous_subtypeVal).prod hW), ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hθ']
    exact mem_image_of_mem F ⟨⟨hl, hr⟩, hθW⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hST ⟨hRS hp.1, hWT hp.2⟩
  · intro b
    exact ((real_side_preconnected l r hRad b).prod hcW.isPreconnected).image F
      hF.continuous.continuousOn
  · rintro b _ ⟨p, hp, rfl⟩
    exact ⟨mem_image_of_mem F ⟨hp.1.1, hp.2⟩, raw_point_mem_half A hp.1.2⟩
  · rintro _ ⟨⟨r', t⟩, ht, rfl⟩
    rcases lt_trichotomy r'.val (0 : ℝ) with hn | hz | hp
    · exact Or.inr (Or.inl ⟨(r', t), ⟨⟨ht.1, hn⟩, ht.2⟩, rfl⟩)
    · have he : r' = CutTopologyCuffCylinder.center := Subtype.ext hz
      subst r'
      exact Or.inl (htrace ▸ mem_range_self t)
    · exact Or.inr (Or.inr ⟨(r', t), ⟨⟨ht.1, hp⟩, ht.2⟩, rfl⟩)

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCollarNeighborhood
