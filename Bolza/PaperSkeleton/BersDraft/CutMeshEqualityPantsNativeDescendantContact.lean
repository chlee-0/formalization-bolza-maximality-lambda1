/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeHalfContact
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeChildVertex
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSideConverse

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeDescendantContact

open Set
open ThinPartTriangleSquare
open CutMeshEqualityPantsNativeHeight CutMeshEqualityPantsNativeChildSide
open CutMeshEqualityPantsNativeContact CutMeshEqualityPantsNativeChildVertex
open CutMeshEqualityPantsNativeHalfContact CutMeshEqualityPantsNativeSideConverse
open CutMeshEqualityPantsNativeRefinement

theorem children_of_contact {S T : NativeTriangle}
    (hS : determinant S.x S.y S.z ≠ 0) (hT : determinant T.x T.y T.z ≠ 0)
    (h : Contact S T) (i j : Fin 4) : Contact (S.child i) (T.child j) := by
  have hsub : (S.child i).region ∩ (T.child j).region ⊆ S.region ∩ T.region :=
    inter_subset_inter (child_subset S i) (child_subset T j)
  rcases h with h | ⟨w, h, hl, hr⟩ | ⟨p, q, h, hl, hr⟩
  · exact .empty (eq_empty_iff_forall_notMem.mpr (fun w hw => hsub.trans h.le hw))
  · rw [h] at hsub
    by_cases hw : w ∈ (S.child i).region ∩ (T.child j).region
    · exact .vertex w (subset_antisymm hsub (singleton_subset_iff.mpr hw))
        (child_parent_vertex S hS hl i hw.1) (child_parent_vertex T hT hr j hw.2)
    · refine .empty (eq_empty_iff_forall_notMem.mpr ?_)
      intro v hv
      obtain rfl := mem_singleton_iff.mp (hsub hv)
      exact hw hv
  · exact contact_of_side_traces (edge_end_ne S hS hl) (hsub.trans h.le)
      (child_side S hS hl i) (child_side T hT hr j)

/-- Refining two triangles with a common face preserves face-to-face
contact at any common depth. -/
theorem descendants_of_contact (n : ℕ) {S T U V : NativeTriangle}
    (hS : determinant S.x S.y S.z ≠ 0) (hT : determinant T.x T.y T.z ≠ 0)
    (h : Contact S T) (hU : U ∈ S.descendants n) (hV : V ∈ T.descendants n) :
    Contact U V := by
  induction n generalizing S T with
  | zero =>
    have hu : U = S := mem_singleton_iff.mp hU
    have hv : V = T := mem_singleton_iff.mp hV
    subst S
    subst T
    exact h
  | succ n ih =>
    obtain ⟨i, hi⟩ := mem_iUnion.mp hU
    obtain ⟨j, hj⟩ := mem_iUnion.mp hV
    exact ih (S := S.child i) (T := T.child j) (child_det S hS i) (child_det T hT j) (children_of_contact hS hT h i j) hi hj

/-- Distinct descendants of one nondegenerate triangle have empty
intersection, a common vertex, or a full common side. -/
theorem distinct_descendants_contact (n : ℕ) {T S U : NativeTriangle}
    (h : determinant T.x T.y T.z ≠ 0)
    (hS : S ∈ T.descendants n) (hU : U ∈ T.descendants n) (hne : S ≠ U) :
    Contact S U := by
  induction n generalizing T with
  | zero =>
    have hs : S = T := mem_singleton_iff.mp hS
    have hu : U = T := mem_singleton_iff.mp hU
    exact (hne (hs.trans hu.symm)).elim
  | succ n ih =>
    obtain ⟨i, hi⟩ := mem_iUnion.mp hS
    obtain ⟨j, hj⟩ := mem_iUnion.mp hU
    by_cases hij : i = j
    · subst j
      exact ih (T := T.child i) (child_det T h i) hi hj
    · exact descendants_of_contact n (child_det T h i) (child_det T h j)
        (children_contact T h hij) hi hj

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeDescendantContact
