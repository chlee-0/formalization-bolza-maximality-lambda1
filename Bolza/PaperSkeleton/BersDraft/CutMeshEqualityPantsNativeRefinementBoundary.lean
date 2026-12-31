/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeEdgeRefinement
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinement
import Bolza.PaperSkeleton.BersDraft.CutMeshTriangleBoundary

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinementBoundary

open Set
open ThinPartFanMeasure
open CutMeshEqualityPantsNativeMidpoint CutMeshEqualityPantsNativeSplit
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsNativeEdgeRefinement
open HyperellipticMidpoint
open scoped UpperHalfPlane

def triangleEdges (T : NativeTriangle) : Set (Sym2 ℍ) := {s(T.x, T.y), s(T.y, T.z), s(T.z, T.x)}

private theorem first_edge (T : NativeTriangle) : s(T.x, T.y) ∈ triangleEdges T := mem_insert _ _

private theorem last_edge (T : NativeTriangle) : s(T.z, T.x) ∈ triangleEdges T :=
  mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))

private theorem edge_split_in_children (T : NativeTriangle) {p q : ℍ}
    (h : s(p, q) ∈ triangleEdges T) :
    ∃ i j : Fin 4, s(p, midpoint p q) ∈ triangleEdges (T.child i) ∧
      s(midpoint p q, q) ∈ triangleEdges (T.child j) := by
  change s(p, q) ∈ ({s(T.x, T.y), s(T.y, T.z), s(T.z, T.x)} : Set (Sym2 ℍ)) at h
  simp only [mem_insert_iff, mem_singleton_iff] at h
  rcases h with h | h | h
  · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, 1, first_edge (T.child 0), last_edge (T.child 1)⟩
    · rw [midpoint_comm T.y T.x, Sym2.eq_swap (a := T.y) (b := midpoint T.x T.y),
        Sym2.eq_swap (a := midpoint T.x T.y) (b := T.x)]
      exact ⟨1, 0, last_edge (T.child 1), first_edge (T.child 0)⟩
  · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨1, 2, first_edge (T.child 1), last_edge (T.child 2)⟩
    · rw [midpoint_comm T.z T.y, Sym2.eq_swap (a := T.z) (b := midpoint T.y T.z),
        Sym2.eq_swap (a := midpoint T.y T.z) (b := T.y)]
      exact ⟨2, 1, last_edge (T.child 2), first_edge (T.child 1)⟩
  · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [midpoint_comm T.z T.x]
      exact ⟨2, 0, first_edge (T.child 2), last_edge (T.child 0)⟩
    · rw [Sym2.eq_swap (a := T.x) (b := midpoint T.x T.z),
        Sym2.eq_swap (a := midpoint T.x T.z) (b := T.z)]
      exact ⟨0, 2, last_edge (T.child 0), first_edge (T.child 2)⟩

/-- Every subdivided original edge is an actual edge of a descendant
triangle at the same depth. -/
theorem edgePairs_on_descendants (n : ℕ) (T : NativeTriangle) {p q : ℍ}
    (h : s(p, q) ∈ triangleEdges T) {e : Sym2 ℍ} (he : e ∈ edgePairs n p q) :
    ∃ S ∈ T.descendants n, e ∈ triangleEdges S := by
  induction n generalizing T p q with
  | zero =>
    have heq : e = s(p, q) := mem_singleton_iff.mp he
    exact ⟨T, mem_singleton T, heq.symm ▸ h⟩
  | succ n ih =>
    obtain ⟨i, j, hi, hj⟩ := edge_split_in_children T h
    rcases (show e ∈ edgePairs n p (midpoint p q) ∪ edgePairs n (midpoint p q) q from he) with he | he
    · obtain ⟨S, hS, hs⟩ := ih (T.child i) hi he
      exact ⟨S, mem_iUnion.mpr ⟨i, hS⟩, hs⟩
    · obtain ⟨S, hS, hs⟩ := ih (T.child j) hj he
      exact ⟨S, mem_iUnion.mpr ⟨j, hS⟩, hs⟩

/-- The subedges indexed by the refined endpoint pairs cover the full
original closed slot and lie in it. -/
theorem edgePairs_cover (n : ℕ) (p q : ℍ) :
    {z | ∃ a b, s(a, b) ∈ edgePairs n p q ∧ z ∈ spoke a b} = spoke p q := by
  induction n generalizing p q with
  | zero =>
    ext z
    constructor
    · rintro ⟨a, b, he, hz⟩
      have heq : s(a, b) = s(p, q) := mem_singleton_iff.mp he
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hz
      · exact (CutMeshTriangleBoundary.spoke_symm _ _).le hz
    · intro hz
      exact ⟨p, q, mem_singleton _, hz⟩
  | succ n ih =>
    rw [spoke_split (midpoint_mem_spoke p q), ← ih p (midpoint p q), ← ih (midpoint p q) q]
    ext z
    constructor
    · rintro ⟨a, b, h, hz⟩
      rcases (show s(a, b) ∈ edgePairs n p (midpoint p q) ∪ edgePairs n (midpoint p q) q from h) with h | h
      · exact Or.inl ⟨a, b, h, hz⟩
      · exact Or.inr ⟨a, b, h, hz⟩
    · rintro (⟨a, b, h, hz⟩ | ⟨a, b, h, hz⟩)
      · exact ⟨a, b, Or.inl h, hz⟩
      · exact ⟨a, b, Or.inr h, hz⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinementBoundary
