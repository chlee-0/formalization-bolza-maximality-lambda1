/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartSideOrientation

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartVertexCycles
open Topology Set
open scoped UpperHalfPlane MatrixGroups
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartBisectorMeasure
open ThinPartBisectorIntersections ThinPartCellSides ThinPartCellGluing ThinPartJunctionStars
open ThinPartBoundaryOrder ThinPartUniformizingAction ThinPartSideOrientation

/-- The proved actual free inverse-side involution, bundled as a permutation. -/
def sidePair (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) : Equiv.Perm (sides Γ x) :=
  (sideInverse_involutive Γ x).toPerm (sideInverse Γ x)

theorem sidePair_value (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (g : sides Γ x) :
    sidePair Γ x g=sideInverse Γ x g := rfl

/-- The actual quotient vertex step: pair the side, then take the actual boundary successor. -/
def vertexSuccessor (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : Equiv.Perm (sides Γ x) :=
  successor Γ h x*sidePair Γ x

/-- The actual projected first junction of each coherently oriented genuine side. -/
def vertexPoint (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : sides Γ x) : quotientJunctions Γ x :=
  ⟨ambientProjection Γ (first Γ h x g),first Γ h x g,(first_mem Γ h x g).1,rfl⟩

/-- An actual vertex step sends the first endpoint to its literal inverse-deck representative. -/
theorem vertex_first (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)]
    (rep : ∀ g : Γ,∃ a : SL(2,ℝ),nativeSL2 a=(g : ℍ ≃ᵢ ℍ))
    (x : ℍ) (g : sides Γ x) :
    first Γ h x (vertexSuccessor Γ h x g)=(g.val : ℍ ≃ᵢ ℍ).symm (first Γ h x g) := by
  change first Γ h x (successor Γ h x (sideInverse Γ x g))=_
  rw [successor_endpoint]
  exact (represented_inverse_endpoints Γ h rep x g).1.symm

/-- Actual projected junctions are preserved by the actual vertex permutation. -/
theorem vertexPoint_preserved (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)]
    (rep : ∀ g : Γ,∃ a : SL(2,ℝ),nativeSL2 a=(g : ℍ ≃ᵢ ℍ))
    (x : ℍ) (g : sides Γ x) : vertexPoint Γ h x (vertexSuccessor Γ h x g)=vertexPoint Γ h x g := by
  apply Subtype.ext
  change ambientProjection Γ (first Γ h x (vertexSuccessor Γ h x g))=_
  rw [vertex_first Γ h rep x g]
  exact projection_invariant Γ g.val⁻¹ (first Γ h x g)

/-- Actual freeness excludes a one-side vertex orbit. -/
theorem vertexSuccessor_ne (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)]
    (rep : ∀ g : Γ,∃ a : SL(2,ℝ),nativeSL2 a=(g : ℍ ≃ᵢ ℍ))
    (x : ℍ) (g : sides Γ x) : vertexSuccessor Γ h x g≠g := by
  intro he
  have hh := vertex_first Γ h rep x g
  rw [he] at hh
  exact g.property.1 (inv_eq_one.mp (localDisjoint_free Γ h g.val⁻¹ _ hh.symm))

theorem vertexPoint_pow (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)]
    (rep : ∀ g : Γ,∃ a : SL(2,ℝ),nativeSL2 a=(g : ℍ ≃ᵢ ℍ))
    (x : ℍ) (g : sides Γ x) (n : ℕ) :
    vertexPoint Γ h x (((vertexSuccessor Γ h x)^n) g)=vertexPoint Γ h x g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,vertexPoint_preserved Γ h rep,ih]

/-- Every actual permutation orbit stays in its complete actual projected junction class.
The converse is a separate geometric completeness obligation. -/
theorem sameCycle_vertexPoint (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)]
    (rep : ∀ g : Γ,∃ a : SL(2,ℝ),nativeSL2 a=(g : ℍ ≃ᵢ ℍ))
    (x : ℍ) (g k : sides Γ x) (hc : (vertexSuccessor Γ h x).SameCycle g k) :
    vertexPoint Γ h x g=vertexPoint Γ h x k := by
  letI : Finite (sides Γ x) := (sides_finite Γ h x).to_subtype
  obtain ⟨n,hn⟩ := hc.exists_nat_pow_eq
  rw [← hn]
  exact (vertexPoint_pow Γ h rep x g n).symm

/-- Every complete actual quotient junction class occurs as a projected first endpoint. -/
theorem vertexPoint_surjective (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : Function.Surjective (vertexPoint Γ h x) := by
  rintro ⟨Q,z,hz,hQ⟩
  let Z : junctions Γ x := ⟨z,hz⟩
  refine ⟨(firstEquiv Γ h x).symm Z,Subtype.ext ?_⟩
  have he := congrArg Subtype.val ((firstEquiv Γ h x).apply_symm_apply Z)
  change ambientProjection Γ (first Γ h x ((firstEquiv Γ h x).symm Z))=Q
  rw [← firstEquiv_value,he]
  exact hQ

end Bolza.ThinPartVertexCycles
