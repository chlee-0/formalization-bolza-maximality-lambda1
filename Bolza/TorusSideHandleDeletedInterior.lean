/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsDeletedBasis
public import Bolza.PaperSkeleton.Model
import all Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCoreDeleted

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleDeletedInterior

open Set Topology PaperSkeleton.Model
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDeletedBasis
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCoreDeleted (ambient_deleted)

private theorem deleted_closed_cover_no_contact {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {U D A B : Set Y} (hU : IsOpen U) (hD : D.Finite) (hbasis : ∀ x ∈ D, DeletedBasisAt x)
    (hA : IsClosed A) (hB : IsClosed B) (hcover : U \ D ⊆ A ∪ B)
    (hd : (U \ D) ∩ (A ∩ B) = ∅) :
    U ∩ (closure ((U \ D) ∩ A) ∩ closure ((U \ D) ∩ B)) = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro x ⟨hx, hxa, hxb⟩
  by_cases hxD : x ∈ D
  · obtain ⟨W, hW, hxW, hsub, hconn⟩ := (hbasis x hxD).finite_exceptional hD hxD U hU hx
    obtain ⟨y, hyW, hyS, hyA⟩ := mem_closure_iff.mp hxa W hW hxW
    obtain ⟨z, hzW, hzS, hzB⟩ := mem_closure_iff.mp hxb W hW hxW
    have hWS : W \ D ⊆ U \ D := fun w hw => ⟨hsub hw.1, hw.2⟩
    have hWd : (W \ D) ∩ (A ∩ B) = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro w ⟨hw, hAB⟩
      have hm : w ∈ (U \ D) ∩ (A ∩ B) := ⟨hWS hw, hAB⟩
      simpa only [hd, mem_empty_iff_false] using hm
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn A B hA hB
        (hWS.trans hcover) hWd with hleft | hright
    · have hm : z ∈ (U \ D) ∩ (A ∩ B) := ⟨hzS, hleft ⟨hzW, hzS.2⟩, hzB⟩
      simpa only [hd, mem_empty_iff_false] using hm
    · have hm : y ∈ (U \ D) ∩ (A ∩ B) := ⟨hyS, hyA, hright ⟨hyW, hyS.2⟩⟩
      simpa only [hd, mem_empty_iff_false] using hm
  · have hm : x ∈ (U \ D) ∩ (A ∩ B) :=
      ⟨⟨hx, hxD⟩, closure_minimal inter_subset_right hA hxa, closure_minimal inter_subset_right hB hxb⟩
    simpa only [hd, mem_empty_iff_false] using hm

/-- Removing finitely many points preserves preconnectedness on a
surface when the complement is dense in the original open set. -/
theorem preconnected_open_sdiff_finite (X : Surface) {U D : Set X.carrier}
    (hU : IsOpen U) (hconn : IsPreconnected U) (hD : D.Finite)
    (hdense : U ⊆ closure (U \ D)) : IsPreconnected (U \ D) := by
  apply isPreconnected_iff_subset_of_disjoint_closed.mpr
  intro A B hA hB hcover hd
  have hsplit : U \ D ⊆ ((U \ D) ∩ A) ∪ ((U \ D) ∩ B) := by
    intro x hx
    exact (hcover hx).elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)
  have hcov : U ⊆ closure ((U \ D) ∩ A) ∪ closure ((U \ D) ∩ B) := by
    rw [← closure_union]
    exact hdense.trans (closure_mono hsplit)
  have hdis := deleted_closed_cover_no_contact hU hD (fun x _ => ambient_deleted x) hA hB hcover hd
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn _ _
      isClosed_closure isClosed_closure hcov hdis with hleft | hright
  · exact Or.inl (sdiff_subset.trans (hleft.trans (closure_minimal inter_subset_right hA)))
  · exact Or.inr (sdiff_subset.trans (hright.trans (closure_minimal inter_subset_right hB)))

end Bolza.TorusSideHandleDeletedInterior
