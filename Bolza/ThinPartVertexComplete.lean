/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartStarConnected

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartVertexComplete
open Topology Set
open scoped UpperHalfPlane MatrixGroups
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartNativeDirichlet
open ThinPartBisectorMeasure ThinPartBisectorIntersections ThinPartCellSides ThinPartCellGluing
open ThinPartJunctionStars ThinPartBoundaryOrder ThinPartUniformizingAction
open ThinPartSideOrientation ThinPartVertexCycles

/-- The unique genuine side starting at the full actual inverse representative of a junction. -/
def sideAt (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x z : ℍ) (hz : z∈junctions Γ x) (g : star Γ x z) : sides Γ x :=
  (firstEquiv Γ h x).symm ⟨(ThinPartJunctionStars.representative Γ x z g).val,
    representative_junction Γ x z hz g⟩

theorem sideAt_first (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x z : ℍ) (hz : z∈junctions Γ x) (g : star Γ x z) :
    first Γ h x (sideAt Γ h x z hz g)=(ThinPartJunctionStars.representative Γ x z g).val :=
  congrArg Subtype.val ((firstEquiv Γ h x).apply_symm_apply _)

/-- A genuine shared side germ is exactly one vertex step, in one of its two directions. -/
theorem adjacent_vertex_step (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)]
    (rep : ∀ g : Γ,∃ a : SL(2,ℝ),nativeSL2 a=(g : ℍ ≃ᵢ ℍ))
    (x z : ℍ) (hz : z∈junctions Γ x) (g k : star Γ x z)
    (hadj : ThinPartStarConnected.adjacent Γ x z g k) :
    vertexSuccessor Γ h x (sideAt Γ h x z hz g)=sideAt Γ h x z hz k ∨
      vertexSuccessor Γ h x (sideAt Γ h x z hz k)=sideAt Γ h x z hz g := by
  obtain ⟨a,hak,ha⟩ := hadj
  let p := (ThinPartJunctionStars.representative Γ x z g).val
  let q := (ThinPartJunctionStars.representative Γ x z k).val
  have hp : p∈junctions Γ x := representative_junction Γ x z hz g
  have hq : q=(a.val : ℍ ≃ᵢ ℍ).symm p := by
    change (k.val : ℍ ≃ᵢ ℍ).symm z=(a.val : ℍ ≃ᵢ ℍ).symm ((g.val : ℍ ≃ᵢ ℍ).symm z)
    rw [← hak]
    rfl
  dsimp only [q] at hq
  have he : p∈({first Γ h x a,last Γ h x a} : Set ℍ) := (endpoints Γ h x a).2.1 ▸ ⟨hp,ha⟩
  rcases (show p=first Γ h x a ∨ p=last Γ h x a by simpa using he) with he | he
  · left
    have hg : sideAt Γ h x z hz g=a := first_injective Γ h x ((sideAt_first Γ h x z hz g).trans he)
    apply first_injective Γ h x
    rw [hg,vertex_first Γ h rep,sideAt_first,hq,he]
  · right
    have hg : sideAt Γ h x z hz g=successor Γ h x a :=
      first_injective Γ h x ((sideAt_first Γ h x z hz g).trans (he.trans (successor_endpoint Γ h x a).symm))
    have hk : sideAt Γ h x z hz k=sideInverse Γ x a := by
      apply first_injective Γ h x
      rw [sideAt_first,hq,he]
      exact (represented_inverse_endpoints Γ h rep x a).2
    rw [hk,hg]
    change successor Γ h x (sideInverse Γ x (sideInverse Γ x a))=successor Γ h x a
    rw [sideInverse_involutive]

/-- Complete actual star chains induce complete vertex-permutation orbit connections. -/
theorem star_sameCycle (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)]
    (rep : ∀ g : Γ,∃ a : SL(2,ℝ),nativeSL2 a=(g : ℍ ≃ᵢ ℍ))
    (x z : ℍ) (hz : z∈junctions Γ x) (g k : star Γ x z) :
    (vertexSuccessor Γ h x).SameCycle (sideAt Γ h x z hz g) (sideAt Γ h x z hz k) := by
  have hc := ThinPartStarConnected.star_reachable Γ h x z hz g k
  induction hc with
  | refl => exact Equiv.Perm.SameCycle.refl _ _
  | @tail b c hbc hstep ih =>
    rcases adjacent_vertex_step Γ h rep x z hz b c hstep with he | he
    · exact ih.trans ⟨1,by simpa only [zpow_one] using he⟩
    · exact ih.trans (Equiv.Perm.SameCycle.symm ⟨1,by simpa only [zpow_one] using he⟩)

/-- Every pair of sides with the same actual projected first junction belongs to one actual vertex orbit. -/
theorem vertexPoint_sameCycle (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)]
    (rep : ∀ g : Γ,∃ a : SL(2,ℝ),nativeSL2 a=(g : ℍ ≃ᵢ ℍ))
    (x : ℍ) (g k : sides Γ x) (he : vertexPoint Γ h x g=vertexPoint Γ h x k) :
    (vertexSuccessor Γ h x).SameCycle g k := by
  let z := first Γ h x g
  have hz : z∈junctions Γ x := (first_mem Γ h x g).1
  let G : star Γ x z := ⟨1,one_mem_star Γ x z hz.1⟩
  let Q : cellFiber Γ x z := ⟨first Γ h x k,(first_mem Γ h x k).1.1,
    (congrArg Subtype.val he).symm⟩
  obtain ⟨K,hK⟩ := representative_surjective Γ x z Q
  have hG : sideAt Γ h x z hz G=g := by
    apply first_injective Γ h x
    rw [sideAt_first]
    rfl
  have hK' : sideAt Γ h x z hz K=k := by
    apply first_injective Γ h x
    exact (sideAt_first Γ h x z hz K).trans (congrArg Subtype.val hK)
  have hc := star_sameCycle Γ h rep x z hz G K
  rwa [hG,hK'] at hc

/-- The cycles of the actual vertex permutation are exactly the complete actual quotient junction classes. -/
theorem sameCycle_iff_vertexPoint (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)]
    (rep : ∀ g : Γ,∃ a : SL(2,ℝ),nativeSL2 a=(g : ℍ ≃ᵢ ℍ))
    (x : ℍ) (g k : sides Γ x) :
    (vertexSuccessor Γ h x).SameCycle g k ↔ vertexPoint Γ h x g=vertexPoint Γ h x k :=
  ⟨sameCycle_vertexPoint Γ h rep x g k,vertexPoint_sameCycle Γ h rep x g k⟩

end Bolza.ThinPartVertexComplete
