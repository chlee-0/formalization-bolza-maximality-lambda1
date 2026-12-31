/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaWallChamber
public import Bolza.TorusTwoHoledCutIndexedSideFrontier

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaBankConnection

open Set Model Geodesics
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedBands
open TorusTwoHoledCutIndexedHalfTubes TorusTwoHoledCutIndexedSides
open TorusTwoHoledCutIndexedSideFrontier
open HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon ThinPartNativeHalfspaces
open HighSystoleGeometryBetaWallChamber
open scoped UpperHalfPlane

private theorem clear_single {X : Surface} (β : SimpleGeodesic X)
    (A : Collars (fun _ : Fin 1 => β)) : clearAt A 0 = (range β.path)ᶜ := by
  rw [clearAt_zero]
  congr 1
  ext z
  constructor
  · intro hz
    obtain ⟨_, h⟩ := mem_iUnion.mp hz
    exact h
  · intro hz
    exact mem_iUnion.mpr ⟨0, hz⟩

/-- If the two open half-collars meet a single connected subset of the
complement, every point in that complement is in their component. -/
theorem preconnected_of_joined_banks {X : Surface} (β : SimpleGeodesic X)
    (A : Collars (fun _ : Fin 1 => β))
    {T : Set X.carrier} (hT : IsPreconnected T) (hTc : T ⊆ (range β.path)ᶜ)
    (hf : ∃ p, halfMap A (le_rfl : (0 : ℝ) ≤ 0) (0, false) p ∈ T)
    (ht : ∃ p, halfMap A (le_rfl : (0 : ℝ) ≤ 0) (0, true) p ∈ T) :
    IsPreconnected (range β.path)ᶜ := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := ht
  have hqc : halfMap A (le_rfl : (0 : ℝ) ≤ 0) (0, true) q ∈ clearAt A 0 := by
    rw [clear_single β A]
    exact hTc hq
  let k := owner A (0, false)
  let j := owner A (0, true)
  have hpk : halfMap A (le_rfl : (0 : ℝ) ≤ 0) (0, false) p ∈ side A k :=
    halfMap_mem_side A (0, false) p
  have hqj : halfMap A (le_rfl : (0 : ℝ) ≤ 0) (0, true) q ∈ side A j :=
    halfMap_mem_side A (0, true) q
  have hkj : k = j := by
    by_contra hne
    have hTc' : T ⊆ clearAt A 0 := by rwa [clear_single β A]
    let B := closure (side A k)
    let C := (side A k)ᶜ
    have hcover : T ⊆ B ∪ C := by
      intro x _
      by_cases h : x ∈ side A k
      · exact Or.inl (subset_closure h)
      · exact Or.inr h
    have hdis : T ∩ (B ∩ C) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      exact hx.2.2 (side_closed_in_clear A k ⟨hx.2.1, hTc' hx.1⟩)
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hT B C
        isClosed_closure (side_open A k).isClosed_compl hcover hdis with h | h
    · exact Set.disjoint_left.mp (side_disjoint A hne)
        (side_closed_in_clear A k ⟨h hq, hqc⟩) hqj
    · exact h hp hpk
  have hall (i : SideIndex A) : i = k := by
    obtain ⟨⟨s, b⟩, he⟩ := owner_surjective A i
    have hs : s = 0 := Subsingleton.elim _ _
    subst s
    cases b
    · exact he.symm
    · exact he.symm.trans hkj.symm
  have he : (range β.path)ᶜ = side A k := by
    rw [← clear_single β A, ← side_union A]
    exact Subset.antisymm
      (iUnion_subset fun i => (congrArg (side A) (hall i)).subset)
      (subset_iUnion (side A) k)
  rw [he]
  exact (side_connected A k).isPreconnected

/-- Two lifts of a point of the old cuff can certify nonseparation of the
new geodesic. Each must have the same wall signs as a lift of one of the
two open half-collars of the new geodesic. -/
theorem preconnected_of_lifted_bank_scores {X : Surface} (β : SimpleGeodesic X)
    (A : Collars (fun _ : Fin 1 => β)) {ι : Type} (L : ι → GeodesicLine)
    (hwall : (⋃ i, (L i).carrier) = X.projection ⁻¹' range β.path)
    (z u : Bool → ℍ) (hz : X.projection (z false) = X.projection (z true))
    (hu : ∀ b, X.projection (u b) ∈ range (halfMap A (le_rfl : (0 : ℝ) ≤ 0) (0, b)))
    (hs : ∀ b i, 0 < affineScore (L i) (coordinates (z b)) *
      affineScore (L i) (coordinates (u b))) :
    IsPreconnected (range β.path)ᶜ := by
  obtain ⟨T, hT, hzT, huT, hTc⟩ := projected_chamber_of_same_scores β L hwall (hs false)
  obtain ⟨U, hU, hzU, huU, hUc⟩ := projected_chamber_of_same_scores β L hwall (hs true)
  have hzU' : X.projection (z false) ∈ U := by rwa [hz]
  have hJ := IsPreconnected.union (X.projection (z false)) hzT hzU' hT hU
  obtain ⟨p, hp⟩ := hu false
  obtain ⟨q, hq⟩ := hu true
  apply preconnected_of_joined_banks β A hJ (union_subset hTc hUc)
  · refine ⟨p, ?_⟩
    rw [hp]
    exact Or.inl huT
  · refine ⟨q, ?_⟩
    rw [hq]
    exact Or.inr huU

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaBankConnection
