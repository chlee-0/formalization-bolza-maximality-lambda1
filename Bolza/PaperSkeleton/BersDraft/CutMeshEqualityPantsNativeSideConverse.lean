/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeChildSide
import Bolza.ThinPartTriangleDirections

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSideConverse

open Set
open ThinPartFanMeasure ThinPartTriangleSquare ThinPartTriangleDirections
open CutMeshEqualityPantsNativeHeight CutMeshEqualityPantsNativeChildRotation
open CutMeshEqualityPantsNativeChildSide CutMeshTriangleBoundary
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsNativeRefinementBoundary
open CutMeshEqualityPantsNativeEdgeRefinement
open scoped UpperHalfPlane

private theorem edge_of_first_side (T : NativeTriangle) (h : determinant T.x T.y T.z ≠ 0)
    {a b : ℍ} (he : s(a, b) ∈ triangleEdges T) (ha : a ∈ spoke T.x T.y) (hb : b ∈ spoke T.x T.y) :
    s(a, b) = s(T.x, T.y) := by
  let H := height T 0 0 1
  obtain ⟨hx, hy, hz⟩ := height_vertices T h 0 0 1
  have hside := triangle_zero_side T H hx hy (show 0 < H.value T.z by
    change 0 < (height T 0 0 1).value T.z
    rw [hz]
    exact zero_lt_one)
  have hnot : T.z ∉ spoke T.x T.y := by
    intro hz'
    rw [← hside] at hz'
    exact one_ne_zero (hz.symm.trans hz'.2)
  simp only [triangleEdges, mem_insert_iff, mem_singleton_iff] at he
  rcases he with he | he | he
  · exact he
  all_goals
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals first | exact (hnot ha).elim | exact (hnot hb).elim

private theorem edge_of_side (T : NativeTriangle) (h : determinant T.x T.y T.z ≠ 0)
    {p q a b : ℍ} (hpq : s(p, q) ∈ triangleEdges T)
    (hab : s(a, b) ∈ triangleEdges T) (ha : a ∈ spoke p q) (hb : b ∈ spoke p q) :
    s(a, b) = s(p, q) := by
  have xy := edge_of_first_side T h hab
  have yz := edge_of_first_side (rotate T) (by rwa [rotate_det])
    (show s(a, b) ∈ triangleEdges (rotate T) by rwa [rotate_edges])
  have zx := edge_of_first_side (rotate (rotate T)) (by rwa [rotate_det, rotate_det])
    (show s(a, b) ∈ triangleEdges (rotate (rotate T)) by rwa [rotate_edges, rotate_edges])
  simp only [triangleEdges, mem_insert_iff, mem_singleton_iff] at hpq
  have reverse {x y : ℍ} (f : a ∈ spoke x y → b ∈ spoke x y → s(a, b) = s(x, y))
      (h₁ : a ∈ spoke y x) (h₂ : b ∈ spoke y x) : s(a, b) = s(y, x) := by
    rw [spoke_symm y x] at h₁ h₂
    exact (f h₁ h₂).trans Sym2.eq_swap
  rcases hpq with hpq | hpq | hpq <;> rcases Sym2.eq_iff.mp hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact xy ha hb
  · exact reverse xy ha hb
  · exact yz ha hb
  · exact reverse yz ha hb
  · exact zx ha hb
  · exact reverse zx ha hb

theorem edge_end_ne (T : NativeTriangle) (h : determinant T.x T.y T.z ≠ 0)
    {a b : ℍ} (he : s(a, b) ∈ triangleEdges T) : a ≠ b := by
  obtain ⟨hxy, hxz, hyz⟩ := determinant_vertices T.x T.y T.z h
  simp only [triangleEdges, mem_insert_iff, mem_singleton_iff] at he
  rcases he with he | he | he <;> rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hxy
  · exact hxy.symm
  · exact hyz
  · exact hyz.symm
  · exact hxz.symm
  · exact hxz

/-- A descendant edge lying in a parent side belongs to the prescribed
refinement of that same side. It suffices to check its two endpoints. -/
theorem descendant_edge_on_parent_side (n : ℕ) (T S : NativeTriangle)
    (hT : determinant T.x T.y T.z ≠ 0) (hS : S ∈ T.descendants n)
    {p q a b : ℍ} (hpq : s(p, q) ∈ triangleEdges T)
    (hab : s(a, b) ∈ triangleEdges S) (ha : a ∈ spoke p q) (hb : b ∈ spoke p q) :
    s(a, b) ∈ edgePairs n p q := by
  induction n generalizing T p q with
  | zero =>
    have he : S = T := mem_singleton_iff.mp hS
    subst S
    exact mem_singleton_iff.mpr (edge_of_side T hT hpq hab ha hb)
  | succ n ih =>
    obtain ⟨i, hi⟩ := mem_iUnion.mp hS
    obtain ⟨haV, hbV⟩ := edge_vertices hab
    have hsub := NativeTriangle.descendant_region_subset hi
    have ha' : a ∈ (T.child i).region ∩ spoke p q := ⟨hsub (vertexSet_subset_region S haV), ha⟩
    have hb' : b ∈ (T.child i).region ∩ spoke p q := ⟨hsub (vertexSet_subset_region S hbV), hb⟩
    have hd := child_det T hT i
    rcases child_side T hT hpq i with h | ⟨h, _⟩ | ⟨h, he⟩ | ⟨h, he⟩
    · exact ((h ▸ ha') : a ∈ (∅ : Set ℍ)).elim
    · have h₁ : a = HyperellipticMidpoint.midpoint p q := mem_singleton_iff.mp (h ▸ ha')
      have h₂ : b = HyperellipticMidpoint.midpoint p q := mem_singleton_iff.mp (h ▸ hb')
      exact (edge_end_ne S (NativeTriangle.descendant_det_ne hd hi) hab (h₁.trans h₂.symm)).elim
    · exact Or.inl (ih (T.child i) hd hi he (h ▸ ha') (h ▸ hb'))
    · exact Or.inr (ih (T.child i) hd hi he (h ▸ ha') (h ▸ hb'))

theorem descendant_edge_on_parent_side_of_subset (n : ℕ) (T S : NativeTriangle)
    (hT : determinant T.x T.y T.z ≠ 0) (hS : S ∈ T.descendants n)
    {p q a b : ℍ} (hpq : s(p, q) ∈ triangleEdges T)
    (hab : s(a, b) ∈ triangleEdges S) (hsub : spoke a b ⊆ spoke p q) :
    s(a, b) ∈ edgePairs n p q :=
  descendant_edge_on_parent_side n T S hT hS hpq hab
    (hsub (spoke_left a b)) (hsub (spoke_right a b))

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSideConverse
