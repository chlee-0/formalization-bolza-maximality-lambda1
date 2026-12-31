/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexComplete
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartVertexParity
open Topology Set
open scoped UpperHalfPlane MatrixGroups
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartCellSides ThinPartCellGluing
open ThinPartBisectorIntersections ThinPartJunctionStars ThinPartBoundaryOrder
open ThinPartUniformizingAction ThinPartVertexCycles ThinPartVertexComplete ThinPartCellAreaCount

/-- A representative actual side for each complete actual projected first-junction class. -/
def vertexSide (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (Q : quotientJunctions Γ x) : sides Γ x :=
  Classical.choose (vertexPoint_surjective Γ h x Q)

theorem vertexSide_point (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (Q : quotientJunctions Γ x) :
    vertexPoint Γ h x (vertexSide Γ h x Q)=Q := Classical.choose_spec (vertexPoint_surjective Γ h x Q)

/-- Actual quotient junction classes select actual nontrivial factors of the actual vertex permutation. -/
def vertexFactor (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)]
    (rep : ∀ g : Γ,∃ a : SL(2,ℝ),nativeSL2 a=(g : ℍ ≃ᵢ ℍ))
    (x : ℍ) [Fintype (sides Γ x)] [DecidableEq (sides Γ x)] (Q : quotientJunctions Γ x) :
    (vertexSuccessor Γ h x).cycleFactorsFinset :=
  ⟨(vertexSuccessor Γ h x).cycleOf (vertexSide Γ h x Q),
    Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
      (Equiv.Perm.mem_support.mpr (vertexSuccessor_ne Γ h rep x _))⟩

/-- The derived complete vertex-orbit theorem gives a bijection with all actual cycle factors. -/
theorem vertexFactor_bijective (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)]
    (rep : ∀ g : Γ,∃ a : SL(2,ℝ),nativeSL2 a=(g : ℍ ≃ᵢ ℍ))
    (x : ℍ) [Fintype (sides Γ x)] [DecidableEq (sides Γ x)] :
    Function.Bijective (vertexFactor Γ h rep x) := by
  constructor
  · intro Q R he
    have hc : (vertexSuccessor Γ h x).SameCycle (vertexSide Γ h x R) (vertexSide Γ h x Q) := by
      have hh := congrArg (fun c : (vertexSuccessor Γ h x).cycleFactorsFinset => (c.val) (vertexSide Γ h x Q)) he
      change (vertexSuccessor Γ h x).cycleOf (vertexSide Γ h x Q) (vertexSide Γ h x Q)=
        (vertexSuccessor Γ h x).cycleOf (vertexSide Γ h x R) (vertexSide Γ h x Q) at hh
      rw [Equiv.Perm.cycleOf_apply_self,Equiv.Perm.cycleOf_apply] at hh
      by_contra hn
      rw [if_neg hn] at hh
      exact vertexSuccessor_ne Γ h rep x _ hh
    have hp := sameCycle_vertexPoint Γ h rep x _ _ hc
    rw [vertexSide_point,vertexSide_point] at hp
    exact hp.symm
  · intro c
    obtain ⟨g,hg⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.property).1.nonempty_support
    refine ⟨vertexPoint Γ h x g,Subtype.ext ?_⟩
    change (vertexSuccessor Γ h x).cycleOf (vertexSide Γ h x (vertexPoint Γ h x g))=c.val
    have hc := vertexPoint_sameCycle Γ h rep x _ g (vertexSide_point Γ h x _)
    exact hc.cycleOf_eq.trans (Equiv.Perm.cycle_is_cycleOf hg c.property).symm

/-- The number of actual vertex cycle factors equals the number of complete actual quotient junctions. -/
theorem vertex_cycleType_card (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)]
    (rep : ∀ g : Γ,∃ a : SL(2,ℝ),nativeSL2 a=(g : ℍ ≃ᵢ ℍ))
    (x : ℍ) [Fintype (sides Γ x)] [DecidableEq (sides Γ x)] :
    (vertexSuccessor Γ h x).cycleType.card=Nat.card (quotientJunctions Γ x) := by
  have he := Nat.card_eq_of_bijective _ (vertexFactor_bijective Γ h rep x)
  simpa [Equiv.Perm.cycleType_def,Nat.card_eq_fintype_card] using he.symm

/-- Full support is derived from actual freeness, so fixed points are not silently lost from the cycle count. -/
theorem vertex_support (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)]
    (rep : ∀ g : Γ,∃ a : SL(2,ℝ),nativeSL2 a=(g : ℍ ≃ᵢ ℍ))
    (x : ℍ) [Fintype (sides Γ x)] [DecidableEq (sides Γ x)] :
    (vertexSuccessor Γ h x).supportFinset=Finset.univ := by
  ext g
  simp only [Equiv.Perm.mem_supportFinset_iff,Finset.mem_univ,iff_true]
  exact vertexSuccessor_ne Γ h rep x g

/-- The actual free inverse-side permutation has sign (-1)^E. -/
theorem sidePair_sign (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) [Fintype (sides Γ x)] [DecidableEq (sides Γ x)] :
    Equiv.Perm.sign (sidePair Γ x)=(-1)^(Nat.card (edges Γ x)) := by
  have he : (sidePair Γ x)^2=1 := by
    apply Equiv.ext
    intro g
    rw [pow_two,Equiv.Perm.mul_apply]
    change sideInverse Γ x (sideInverse Γ x g)=g
    exact sideInverse_involutive Γ x g
  letI : IsEmpty (Function.fixedPoints (sidePair Γ x)) := ⟨fun g => sideInverse_ne Γ h x g.val g.property⟩
  have hf : Fintype.card (Function.fixedPoints (sidePair Γ x))=0 := Fintype.card_of_isEmpty
  rw [Equiv.Perm.sign_of_pow_two_eq_one he,hf,tsub_zero,
    ← Nat.card_eq_fintype_card,sides_card_edges Γ h x]
  simp

/-- Complete actual vertex cycles and the actual even side count give sign (-1)^V. -/
theorem vertex_sign (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)]
    (rep : ∀ g : Γ,∃ a : SL(2,ℝ),nativeSL2 a=(g : ℍ ≃ᵢ ℍ))
    (x : ℍ) [Fintype (sides Γ x)] [DecidableEq (sides Γ x)] :
    Equiv.Perm.sign (vertexSuccessor Γ h x)=(-1)^(Nat.card (quotientJunctions Γ x)) := by
  rw [Equiv.Perm.sign_of_cycleType,Equiv.Perm.sum_cycleType,vertex_support Γ h rep,
    Finset.card_univ,← Nat.card_eq_fintype_card,sides_card_edges Γ h x,vertex_cycleType_card Γ h rep]
  simp [pow_add,pow_mul]

/-- The actual geometric side and complete vertex counts have odd sum for the supplied oriented action. -/
theorem edges_vertices_odd (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)]
    (rep : ∀ g : Γ,∃ a : SL(2,ℝ),nativeSL2 a=(g : ℍ ≃ᵢ ℍ)) (x : ℍ) :
    Odd (Nat.card (quotientJunctions Γ x)+Nat.card (edges Γ x)) := by
  classical
  letI : Fintype (sides Γ x) := (sides_finite Γ h x).fintype
  have hs : (-1 : ℤˣ)^(Nat.card (quotientJunctions Γ x))=
      -(-1 : ℤˣ)^(Nat.card (edges Γ x)) := by
    rw [← vertex_sign Γ h rep x,vertexSuccessor,map_mul,successor_sign Γ h x,sidePair_sign Γ h x]
    simp
  have hi : (-1 : ℤ)^(Nat.card (quotientJunctions Γ x))=
      -(-1 : ℤ)^(Nat.card (edges Γ x)) := congrArg (fun u : ℤˣ => (u : ℤ)) hs
  have hh : (-1 : ℤ)^(Nat.card (quotientJunctions Γ x)+Nat.card (edges Γ x))= -1 := by
    rw [pow_add,hi,neg_mul,← pow_add,← two_mul,pow_mul]
    norm_num
  exact (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℤ)≠1)).mp hh

/-- Positivity of actual Gram area and the derived oriented parity exclude the remaining two-pi count. -/
theorem edges_ge_vertices_add_three (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)]
    (rep : ∀ g : Γ,∃ a : SL(2,ℝ),nativeSL2 a=(g : ℍ ≃ᵢ ℍ)) (x : ℍ) :
    Nat.card (quotientJunctions Γ x)+3≤Nat.card (edges Γ x) := by
  have hl := edges_ge_vertices_add_two Γ h x
  obtain ⟨k,hk⟩ := edges_vertices_odd Γ h rep x
  omega

/-- The independently defined actual quotient Gram area is at least four-pi for the supplied oriented action. -/
theorem quotient_area_ge_four_pi (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)]
    (rep : ∀ g : Γ,∃ a : SL(2,ℝ),nativeSL2 a=(g : ℍ ≃ᵢ ℍ)) (x : ℍ) :
    4*Real.pi≤(ThinPartAmbientVolume.metricVolume Γ h univ).toReal :=
  (quotient_area_ge_four_pi_iff Γ h x).mpr (edges_ge_vertices_add_three Γ h rep x)

end Bolza.ThinPartVertexParity
