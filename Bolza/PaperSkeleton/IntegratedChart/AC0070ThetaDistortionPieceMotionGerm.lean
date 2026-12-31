/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.Straightening.Simplicity
import Bolza.ThetaFamily.Symmetry.MotionGerm
import Bolza.ThinPartNativeMinimum

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPieceMotionGerm

open Set Filter Topology Metric
open PaperSkeleton.Model (Surface)
open PaperSkeleton.Straightening.Simplicity (projection_eq_iff_deck)
open ThetaFamily.Symmetry.MotionGerm (finite_isometry_germ)
open scoped UpperHalfPlane

private theorem finite_developments (X : Surface) {J : Type*} [Finite J]
    (C : J → Set ℍ) (hC : ∀ j, IsCompact (C j)) (A : J → ℍ ≃ᵢ ℍ) (z : ℍ) :
    ∃ I : Set X.group, I.Finite ∧
      ∀ j p, p ∈ C j → ∀ {k : X.group},
        (k : ℍ ≃ᵢ ℍ) (A j p) ∈ ball z 1 → k ∈ I := by
  let K : Set ℍ := ⋃ j, A j '' C j
  have hK : IsCompact K := isCompact_iUnion fun j => (hC j).image (A j).continuous
  obtain ⟨R, _, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 z
  refine ⟨_, ThinPartNativeMinimum.finite_motions X.group X.disjoint K hK (R + 1), ?_⟩
  intro j p hp k hk
  have hAp : A j p ∈ K := mem_iUnion.mpr ⟨j, p, hp, rfl⟩
  refine ⟨A j p, hAp, ?_⟩
  have hR₁ := mem_closedBall.mp (hKR hAp)
  have hR₂ := (mem_ball.mp hk).le
  rw [dist_comm ((k : ℍ ≃ᵢ ℍ) (A j p)) z] at hR₂
  exact (dist_triangle _ z _).trans (add_le_add hR₁ hR₂)

/-- Paired compact developments determine one local transition between
two open native lifts. The choice of pieces may change at a seam. -/
theorem pieceMotion_germ (X Y : Surface) {M J : Type*} [TopologicalSpace M] [Finite J]
    (C : J → Set ℍ) (hC : ∀ j, IsCompact (C j)) (A B : J → ℍ ≃ᵢ ℍ)
    {f g : M → ℍ} (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (hPieces : ∀ x, ∃ j p, p ∈ C j ∧ X.projection (A j p) = X.projection (f x) ∧
      Y.projection (B j p) = Y.projection (g x)) (x : M) :
    ∃ T : ℍ ≃ᵢ ℍ, g =ᶠ[𝓝 x] T ∘ f := by
  obtain ⟨I, hI, hA⟩ := finite_developments X C hC A (f x)
  obtain ⟨L, hL, hB⟩ := finite_developments Y C hC B (g x)
  letI sourceDeckFinite : Finite I := hI.to_subtype
  letI targetDeckFinite : Finite L := hL.to_subtype
  let W : Set M := f ⁻¹' ball (f x) 1 ∩ g ⁻¹' ball (g x) 1
  have hW : IsOpen W := (isOpen_ball.preimage hf.continuous).inter
    (isOpen_ball.preimage hg.continuous)
  have hxW : x ∈ W :=
    ⟨show f x ∈ ball (f x) 1 from mem_ball_self zero_lt_one,
      show g x ∈ ball (g x) 1 from mem_ball_self zero_lt_one⟩
  let fW : W → ℍ := f ∘ Subtype.val
  let gW : W → ℍ := g ∘ Subtype.val
  let move (j : J × I × L) : ℍ ≃ᵢ ℍ :=
    ((((j.2.1.val : X.group) : ℍ ≃ᵢ ℍ).symm.trans (A j.1).symm).trans (B j.1)).trans
      ((j.2.2.val : Y.group) : ℍ ≃ᵢ ℍ)
  have hMove (u : W) : ∃ j, gW u = move j (fW u) := by
    obtain ⟨j, p, hp, h₁, h₂⟩ := hPieces u.val
    obtain ⟨k, hk⟩ := (projection_eq_iff_deck X _ _).mp h₁
    obtain ⟨d, hd⟩ := (projection_eq_iff_deck Y _ _).mp h₂
    have hkI : k ∈ I := hA j p hp (hk.symm ▸ u.property.1)
    have hdL : d ∈ L := hB j p hp (hd.symm ▸ u.property.2)
    refine ⟨(j, ⟨k, hkI⟩, ⟨d, hdL⟩), ?_⟩
    change g u.val = (d : ℍ ≃ᵢ ℍ) (B j ((A j).symm ((k : ℍ ≃ᵢ ℍ).symm (f u.val))))
    rw [← hk, IsometryEquiv.symm_apply_apply, IsometryEquiv.symm_apply_apply, hd]
  obtain ⟨j, hj⟩ := finite_isometry_germ (hf.comp hW.isOpenEmbedding_subtypeVal)
    (hg.comp hW.isOpenEmbedding_subtypeVal) move hMove (⟨x, hxW⟩ : W)
  refine ⟨move j, ?_⟩
  rw [← hW.isOpenEmbedding_subtypeVal.map_nhds_eq (⟨x, hxW⟩ : W)]
  exact hj

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPieceMotionGerm
