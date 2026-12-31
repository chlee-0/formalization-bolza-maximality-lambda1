/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleClosedLabels
import Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotReparametrization

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleClosedReparam

open Set Topology
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshExistSlotReparametrization (edgePositive_dense)

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]

private theorem closure_open_image (G : C(EdgeDomain, Y)) :
    closure (G '' positiveWeights) = range G := by
  apply Subset.antisymm
  · exact closure_minimal (image_subset_range G positiveWeights) (isCompact_range G.continuous).isClosed
  · rintro _ ⟨t, rfl⟩
    exact image_closure_subset_closure_image G.continuous ⟨t, edgePositive_dense t, rfl⟩

private def rangeChart (G : C(EdgeDomain, Y)) (hG : Function.Injective G) : EdgeDomain ≃ₜ range G := by
  let g (t : EdgeDomain) : range G := ⟨G t, mem_range_self t⟩
  have hc : Continuous g := G.continuous.subtype_mk (fun t => mem_range_self t)
  have hi : Function.Injective g := fun _ _ h =>
    hG (congrArg (fun x : range G => x.val) h)
  have hs : Function.Surjective g := by
    intro x
    obtain ⟨t, ht⟩ := x.property
    exact ⟨t, Subtype.ext ht⟩
  exact (Equiv.ofBijective g ⟨hi, hs⟩).toHomeomorphOfContinuousClosed hc hc.isClosedMap

/-- Equal open images of injective closed slots determine the actual
attaching map, including its values at both endpoints. -/
theorem exists_closed_slot_reparam (G H : C(EdgeDomain, Y))
    (hG : Function.Injective G) (hH : Function.Injective H) (he : G '' positiveWeights = H '' positiveWeights) :
    ∃ E : EdgeDomain ≃ₜ EdgeDomain, ∀ t, G t = H (E t) := by
  have hr : range G = range H := by
    rw [← closure_open_image G, ← closure_open_image H, he]
  let Q := (rangeChart G hG).trans (Homeomorph.setCongr hr)
  let E := Q.trans (rangeChart H hH).symm
  refine ⟨E, fun t => ?_⟩
  exact (congrArg (fun x : range H => x.val)
    ((rangeChart H hH).apply_symm_apply (Q t))).symm

end Bolza.TorusSideHandleClosedReparam
