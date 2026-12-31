/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCapMotion
import all Bolza.TorusSideHandleDeletedInterior
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsHalfBox
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Separation.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCapAvoidance

open Set Topology Filter
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDeletedBasis
open PaperSkeleton.BersDraft.CutMeshEqualityPantsHalfBox (plane_deleted_basis)
open TorusSideHandleDeletedInterior (deleted_closed_cover_no_contact)
open HighSystoleGeometryBetaCapMotion

private theorem open_subset_closure_sdiff_finite {U D : Set ℂ}
    (hU : IsOpen U) (hD : D.Finite) : U ⊆ closure (U \ D) := by
  intro x hx
  apply mem_closure_iff.mpr
  intro V hV hxV
  by_cases hn : ((V ∩ U) \ D).Nonempty
  · obtain ⟨z, hz⟩ := hn
    exact ⟨z, hz.1.1, hz.1.2, hz.2⟩
  · have hsub : V ∩ U ⊆ D := fun z hz => by
      by_contra hzD
      exact hn ⟨z, hz, hzD⟩
    have hi : (V ∩ U).Infinite := infinite_of_mem_nhds x ((hV.inter hU).mem_nhds ⟨hxV, hx⟩)
    exact (hi (hD.subset hsub)).elim

/-- Deleting finitely many protected centers preserves the connected
open region where a cap can move. -/
theorem preconnected_open_sdiff_finite {U D : Set ℂ}
    (hU : IsOpen U) (hc : IsPreconnected U) (hD : D.Finite) :
    IsPreconnected (U \ D) := by
  apply isPreconnected_iff_subset_of_disjoint_closed.mpr
  intro A B hA hB hcover hd
  have hsplit : U \ D ⊆ ((U \ D) ∩ A) ∪ ((U \ D) ∩ B) := by
    intro x hx
    exact (hcover hx).elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)
  have hcov : U ⊆ closure ((U \ D) ∩ A) ∪ closure ((U \ D) ∩ B) := by
    rw [← closure_union]
    exact (open_subset_closure_sdiff_finite hU hD).trans (closure_mono hsplit)
  have hbasis (x : ℂ) : DeletedBasisAt x :=
    of_openEmbedding Complex.equivRealProdCLM.toHomeomorph.isOpenEmbedding (plane_deleted_basis _)
  have hdis := deleted_closed_cover_no_contact hU hD (fun x _ => hbasis x) hA hB hcover hd
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hc _ _
      isClosed_closure isClosed_closure hcov hdis with hleft | hright
  · exact Or.inl (sdiff_subset.trans (hleft.trans (closure_minimal inter_subset_right hA)))
  · exact Or.inr (sdiff_subset.trans (hright.trans (closure_minimal inter_subset_right hB)))

/-- Move the selected cap center while fixing neighborhoods of every
protected center. The compact support lies inside the punctured region. -/
theorem capMotion_avoids_finite {U D : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    (hD : D.Finite) {x y : ℂ} (hx : x ∈ U \ D) (hy : y ∈ U \ D) :
    CapMotion (U \ D) x y :=
  capMotion_of_isPreconnected (hU.sdiff hD.isClosed)
    (preconnected_open_sdiff_finite hU hc hD) hx hy

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCapAvoidance
