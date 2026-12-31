/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistNativeSpokeHalves
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinementBoundary

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistNativeSubedges

open Set
open ThinPartFanMeasure CutMeshTriangleBoundary HyperellipticMidpoint
open CutMeshEqualityPantsNativeEdgeRefinement CutMeshEqualityPantsNativeRefinementBoundary
open CutMeshExistNativeSpokeHalves
open scoped UpperHalfPlane

theorem refined_spoke_subset {p q a b : ℍ} {n : ℕ} (h : s(a,b) ∈ edgePairs n p q) :
    spoke a b ⊆ spoke p q :=
  fun w hw => (edgePairs_cover n p q).le ⟨a, b, h, hw⟩

theorem refined_subedge_ne {p q a b : ℍ} (n : ℕ) (hpq : p ≠ q)
    (h : s(a,b) ∈ edgePairs n p q) : a ≠ b := by
  induction n generalizing p q with
  | zero =>
    have he : s(a,b) = s(p,q) := mem_singleton_iff.mp h
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpq
    · exact hpq.symm
  | succ n ih =>
    have ⟨hl, hr⟩ := midpoint_ne_ends hpq
    rcases (show s(a,b) ∈ edgePairs n p (midpoint p q) ∪ edgePairs n (midpoint p q) q from h) with h | h
    · exact ih hl h
    · exact ih hr h

theorem refined_openSpoke_subset {p q a b : ℍ} (n : ℕ) (h : s(a,b) ∈ edgePairs n p q) :
    openSpoke a b ⊆ openSpoke p q := by
  induction n generalizing p q with
  | zero =>
    have he : s(a,b) = s(p,q) := mem_singleton_iff.mp h
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Subset.rfl
    · exact (openSpoke_reverse _ _).le
  | succ n ih =>
    rcases (show s(a,b) ∈ edgePairs n p (midpoint p q) ∪ edgePairs n (midpoint p q) q from h) with h | h
    · exact (ih h).trans (open_left_subset p q)
    · exact (ih h).trans (open_right_subset p q)

/-- An open subedge has no point in the closed trace of a distinct subedge
of the same native parent segment. -/
theorem refined_openSpoke_disjoint_spoke {p q a b u v : ℍ} (n : ℕ) (hpq : p ≠ q)
    (h : s(a,b) ∈ edgePairs n p q) (h' : s(u,v) ∈ edgePairs n p q) (hne : s(a,b) ≠ s(u,v)) :
    Disjoint (openSpoke a b) (spoke u v) := by
  induction n generalizing p q with
  | zero =>
    have he : s(a,b) = s(p,q) := mem_singleton_iff.mp h
    have he' : s(u,v) = s(p,q) := mem_singleton_iff.mp h'
    exact (hne (he.trans he'.symm)).elim
  | succ n ih =>
    let m := midpoint p q
    have ⟨hl, hr⟩ := midpoint_ne_ends hpq
    rcases (show s(a,b) ∈ edgePairs n p m ∪ edgePairs n m q from h) with h | h
    all_goals rcases (show s(u,v) ∈ edgePairs n p m ∪ edgePairs n m q from h') with h' | h'
    · exact ih hl h h'
    · exact (open_left_disjoint_closed_right hpq).mono
        (refined_openSpoke_subset n h) (refined_spoke_subset h')
    · exact (open_right_disjoint_closed_left hpq).mono
        (refined_openSpoke_subset n h) (refined_spoke_subset h')
    · exact ih hr h h'

end Bolza.PaperSkeleton.BersDraft.CutMeshExistNativeSubedges
