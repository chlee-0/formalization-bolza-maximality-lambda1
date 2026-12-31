/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakTraceLemmasReturningLeg
import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaAxisNeighborhood
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffAxis
import Bolza.PaperSkeleton.Straightening.SimpleGeodesics
import Bolza.PaperSkeleton.ClosedGeodesicsFinite
import Bolza.ThinPartNativeMinimum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorCompanionLiftedCuff

open Set PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.ClosedGeodesics
open PaperSkeleton.Straightening.Carriers PaperSkeleton.Straightening.SimpleGeodesics
open PaperSkeleton.BersDraft.HighSystoleGeometryBetaAxisNeighborhood (cuff_preimage_of_axis)
open PaperSkeleton.BersDraft.HyperellipticQuotientCuffAxis (range_periodic_cuff)
open PaperSkeleton.ClosedGeodesicsFinite (translationLength_eq_of_isConj)
open PeakTraceLemmasWallContact (score score_zero_iff score_continuous)
open PeakTraceLemmasReturningLeg (cuff_walls_for_axis)
open PeakTraceLemmasWallFamily
open scoped UpperHalfPlane

private theorem finite_cuff_lifts {X : Surface} (g : X.group) {K : Set ℍ} (hK : IsCompact K) :
    {j : X.group | (∃ k : X.group, j = k * g * k⁻¹) ∧
      (K ∩ carrier j).Nonempty}.Finite := by
  refine (ThinPartNativeMinimum.finite_motions X.group X.disjoint K hK
    (translationLength X g)).subset ?_
  rintro j ⟨⟨k, rfl⟩, z, hz, hcar⟩
  have hlen : translationLength X (k * g * k⁻¹) = translationLength X g :=
    (translationLength_eq_of_isConj X (isConj_iff.mpr ⟨k, rfl⟩)).symm
  change dist z (((k * g * k⁻¹ : X.group) : ℍ ≃ᵢ ℍ) z) =
    translationLength X (k * g * k⁻¹) at hcar
  exact ⟨z, hz, (hcar.trans hlen).le⟩

private theorem single_wall_of_finite_cover {T K : Set ℍ} (W : WallFamily T)
    (hW : DisjointWalls W) (k : W.Index) {I : Set W.Index}
    (hI : I.Finite) (hc : IsPreconnected K)
    (hK : K ⊆ ⋃ i ∈ I, (W.line i).carrier)
    (hclosed : ∀ i, IsClosed (W.line i).carrier)
    (hk : (K ∩ (W.line k).carrier).Nonempty) : K ⊆ (W.line k).carrier := by
  let U := ⋃ i ∈ (I \ {k}), (W.line i).carrier
  have hfin : (I \ {k}).Finite := hI.subset diff_subset
  have hU : IsClosed U := hfin.isClosed_biUnion (fun i _ => hclosed i)
  have hsub : K ⊆ (W.line k).carrier ∪ U := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hK hz)
    obtain ⟨hiI, hiz⟩ := mem_iUnion.mp hi
    by_cases hei : i = k
    · exact Or.inl (hei ▸ hiz)
    · exact Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨⟨hiI, hei⟩, hiz⟩⟩)
  intro z hz
  by_contra hn
  have hnon : (K ∩ U).Nonempty := ⟨z, hz, (hsub hz).resolve_left hn⟩
  obtain ⟨w, _, hw, hwU⟩ := isPreconnected_closed_iff.mp hc _ _ (hclosed k) hU hsub hk hnon
  obtain ⟨i, hi⟩ := mem_iUnion.mp hwU
  obtain ⟨hiI, hiw⟩ := mem_iUnion.mp hi
  have hik : i ≠ k := fun he => hiI.2 (mem_singleton_iff.mpr he)
  exact disjoint_left.mp (hW (Ne.symm hik)) hw hiw

/-- A compact connected arc over a simple closed cuff lies on a single
lift of that cuff. Only finitely many distinct axes can meet the arc. -/
theorem exists_wall_containing_cuff_path {X : GenusTwo} (α : SimpleGeodesic X.val)
    {o a : ℍ} (A : Path o a) (hA : range A ⊆ X.val.projection ⁻¹' range α.path) :
    ∃ (W : WallFamily (X.val.projection ⁻¹' range α.path)) (i : W.Index),
      DisjointWalls W ∧ range A ⊆ (W.line i).carrier := by
  obtain ⟨g, hg, _, hrep, hlen⟩ := simpleGeodesic_class X.val α
  obtain ⟨D⟩ := axisData_nonempty X.val g hg.1
  obtain ⟨W, hW, hwall⟩ := cuff_walls_for_axis α hrep hlen
  let K := range A
  let J : Set X.val.group := {j | (∃ k : X.val.group, j = k * g * k⁻¹) ∧ (K ∩ carrier j).Nonempty}
  have hJ : J.Finite := finite_cuff_lifts g (isCompact_range A.continuous)
  let I : Set W.Index := {i | ∃ j ∈ J, (W.line i).carrier = carrier j}
  have hiuniq (i i' : W.Index) (j : X.val.group) (hj : j ∈ J)
      (hi : (W.line i).carrier = carrier j) (hi' : (W.line i').carrier = carrier j) : i = i' := by
    by_contra hne
    obtain ⟨z, _, hz⟩ := hj.2
    exact disjoint_left.mp (hW hne) (hi.symm ▸ hz) (hi'.symm ▸ hz)
  have hf (j : J) : ∃ i : W.Index, (W.line i).carrier = carrier j.val := by
    obtain ⟨k, hk⟩ := j.property.1
    rw [hk]
    exact hwall k
  have hI : I.Finite := by
    letI : Finite J := hJ.to_subtype
    refine (finite_range (fun j : J => (hf j).choose)).subset ?_
    rintro i ⟨j, hj, hi⟩
    exact ⟨⟨j, hj⟩, hiuniq _ _ j hj (hf ⟨j, hj⟩).choose_spec hi⟩
  have hproj : X.val.projection '' carrier g = range α.path :=
    (simpleGeodesic_range_eq_projected_carrier α D hrep hlen).symm.trans
      (range_periodic_cuff α)
  have hcover : K ⊆ ⋃ i ∈ I, (W.line i).carrier := by
    intro z hz
    have hz' : z ∈ X.val.projection ⁻¹' range α.path := hA hz
    rw [← cuff_preimage_of_axis α hproj] at hz'
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz'
    rw [← carrier_conj] at hk
    obtain ⟨i, hi⟩ := hwall k
    have hj : k * g * k⁻¹ ∈ J := ⟨⟨k, rfl⟩, ⟨z, hz, hk⟩⟩
    have hiI : i ∈ I := ⟨k * g * k⁻¹, hj, hi⟩
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hiI, hi.symm ▸ hk⟩⟩
  obtain ⟨i, hi⟩ := (W.mem_iff o).mp (hA ⟨0, A.source⟩)
  refine ⟨W, i, hW, single_wall_of_finite_cover W hW i hI
    (isPreconnected_range A.continuous) hcover ?_ ⟨o, ⟨0, A.source⟩, hi⟩⟩
  intro j
  have he : (W.line j).carrier = {z | PeakTraceLemmasWallContact.score (W.line j) z = 0} :=
    Set.ext fun z => (PeakTraceLemmasWallContact.score_zero_iff _ z).symm
  rw [he]
  exact isClosed_eq (PeakTraceLemmasWallContact.score_continuous _) continuous_const

end Bolza.HyperellipticQuotientG9SeparatorCompanionLiftedCuff
