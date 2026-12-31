/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPieceMotionGerm
import Bolza.PaperSkeleton.ClosedGeodesicsLoops

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionNativeTransition

open Set Filter Topology
open PaperSkeleton.Model (Surface projection_surjective)
open PaperSkeleton.ClosedGeodesicsLoops (projection_covering projection_continuous)
open AC0070ThetaDistortionPieceMotionGerm (pieceMotion_germ)
open scoped UpperHalfPlane

private theorem openEmbedding_to_subset {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : IsOpenEmbedding f) {S : Set B} (h : ∀ x, f x ∈ S) :
    IsOpenEmbedding (fun x : A => (⟨f x, h x⟩ : S)) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact hf.continuous.subtype_mk _
  · exact fun _ _ he => hf.injective (congrArg Subtype.val he)
  · intro V hV
    have he : (fun x : A => (⟨f x, h x⟩ : S)) '' V = Subtype.val ⁻¹' (f '' V) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact mem_image_of_mem f hx
      · rintro ⟨x, hx, he⟩
        exact ⟨x, hx, Subtype.ext he⟩
    rw [he]
    exact (hf.isOpenMap V hV).preimage continuous_subtypeVal

/-- A homeomorphism of native open sides specified by paired compact
hexagon developments has a single moving isometry germ even at their seams. -/
theorem native_transition_germ (X Y : Surface) {U : Set X.carrier} {V : Set Y.carrier}
    (hU : IsOpen U) (hV : IsOpen V) (F : U ≃ₜ V)
    {J : Type*} [Finite J] (C : J → Set ℍ) (hC : ∀ j, IsCompact (C j)) (A B : J → ℍ ≃ᵢ ℍ)
    (hPieces : ∀ x : U, ∃ j p, p ∈ C j ∧ X.projection (A j p) = x.val ∧
      Y.projection (B j p) = (F x).val)
    (z : ℍ) (hz : X.projection z ∈ U) :
    ∃ T : ℍ ≃ᵢ ℍ, ∀ᶠ w in 𝓝 z, ∃ hw : X.projection w ∈ U,
      (F ⟨X.projection w, hw⟩).val = Y.projection (T w) := by
  let cx := (projection_covering X).isLocalHomeomorph.localInverseAt z
  let E := cx.target ∩ X.projection ⁻¹' U
  have hE : IsOpen E := cx.open_target.inter (hU.preimage (projection_continuous X))
  have hzE : z ∈ E := ⟨(projection_covering X).isLocalHomeomorph.self_mem_localInverseAt_target, hz⟩
  let j : E → U := fun x => ⟨X.projection x.val, x.property.2⟩
  have hProj : IsOpenEmbedding (fun x : E => X.projection x.val) := by
    have hi : IsOpenEmbedding (fun x : E => (⟨x.val, x.property.1⟩ : cx.target)) :=
      openEmbedding_to_subset hE.isOpenEmbedding_subtypeVal fun x => x.property.1
    have he := cx.symm.isOpenEmbedding_restrict.comp hi
    change IsOpenEmbedding (fun x : E => cx.symm x.val) at he
    rw [(projection_covering X).isLocalHomeomorph.localInverseAt_symm z] at he
    exact he
  have hj : IsOpenEmbedding j := openEmbedding_to_subset hProj _
  let F₀ : E → Y.carrier := fun x => (F (j x)).val
  have hF₀ : IsOpenEmbedding F₀ :=
    hV.isOpenEmbedding_subtypeVal.comp (F.isOpenEmbedding.comp hj)
  obtain ⟨y, hy⟩ := projection_surjective Y (F₀ ⟨z, hzE⟩)
  let cy := (projection_covering Y).isLocalHomeomorph.localInverseAt y
  let G := F₀ ⁻¹' cy.source
  have hG : IsOpen G := cy.open_source.preimage hF₀.continuous
  have hzG : (⟨z, hzE⟩ : E) ∈ G := by
    change F₀ ⟨z, hzE⟩ ∈ cy.source
    rw [← hy]
    exact (projection_covering Y).isLocalHomeomorph.apply_self_mem_localInverseAt_source
  let f : G → ℍ := fun x => x.val.val
  let g : G → ℍ := fun x => cy (F₀ x.val)
  have hf : IsOpenEmbedding f := hE.isOpenEmbedding_subtypeVal.comp hG.isOpenEmbedding_subtypeVal
  have hg : IsOpenEmbedding g :=
    cy.isOpenEmbedding_restrict.comp (openEmbedding_to_subset
      (hF₀.comp hG.isOpenEmbedding_subtypeVal) (fun x : G => x.property))
  have hRead (x : G) : Y.projection (g x) = F₀ x.val :=
    (projection_covering Y).isLocalHomeomorph.apply_localInverseAt_of_mem x.property
  have hP (x : G) : ∃ i p, p ∈ C i ∧ X.projection (A i p) = X.projection (f x) ∧
      Y.projection (B i p) = Y.projection (g x) := by
    obtain ⟨i, p, hp, ha, hb⟩ := hPieces (j x.val)
    exact ⟨i, p, hp, ha, hb.trans (hRead x).symm⟩
  obtain ⟨T, hT⟩ := pieceMotion_germ X Y C hC A B hf hg hP (⟨⟨z, hzE⟩, hzG⟩ : G)
  refine ⟨T, ?_⟩
  rw [← hf.map_nhds_eq (⟨⟨z, hzE⟩, hzG⟩ : G)]
  exact hT.mono fun w hw =>
    ⟨w.val.property.2, (hRead w).symm.trans (congrArg Y.projection hw)⟩

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionNativeTransition
