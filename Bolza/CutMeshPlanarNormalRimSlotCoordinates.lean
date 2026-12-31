/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalOpenSlots

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalRimSlotCoordinates

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedTransport
open CutMeshPlanarNormalRim CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalRimEndpoints
open CutMeshPlanarNormalOpenSlots

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

/-- An arc supported in an actual open slot inherits a continuous injective
parameter in the interior of the original edge interval. -/
theorem exists_open_slot_parameters {I : Type*} [TopologicalSpace I]
    (R : CellRealization K M) (D : DualTree M Finset.univ removed) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p : RetainedSlot M removed) (a : I → Rim) (ha : Continuous a) (hai : Function.Injective a)
    (hsub : range a ⊆ openRimSlot R E hE p) :
    ∃ u : I → unitInterval, Continuous u ∧ Function.Injective u ∧
      (∀ t, u t ≠ 0 ∧ u t ≠ 1) ∧ ∀ t, rimSlot R E hE p (edgeInterval.symm (u t)) = a t := by
  let f := rimSlot R E hE p
  let F (t : EdgeDomain) : range f := ⟨f t, mem_range_self t⟩
  have hfI : Function.Injective F := fun _ _ h =>
    rimSlot_injective R D E hE p (congrArg Subtype.val h)
  have hfS : Function.Surjective F := by
    rintro ⟨z, t, ht⟩
    exact ⟨t, Subtype.ext ht⟩
  let H := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hfI, hfS⟩)
    ((rimSlot_continuous R E hE p).subtype_mk _)
  let A (t : I) : range f := ⟨a t, (hsub (mem_range_self t)).1⟩
  let u (t : I) := edgeInterval (H.symm (A t))
  have hA : Continuous A := ha.subtype_mk _
  have he (t : I) : f (edgeInterval.symm (u t)) = a t := by
    change f (edgeInterval.symm (edgeInterval (H.symm (A t)))) = a t
    rw [edgeInterval.symm_apply_apply]
    exact congrArg Subtype.val (H.apply_symm_apply (A t))
  refine ⟨u, edgeInterval.continuous.comp (H.symm.continuous.comp hA), ?_, ?_, he⟩
  · intro s t h
    exact hai ((he s).symm.trans ((congrArg (f ∘ edgeInterval.symm) h).trans (he t)))
  · intro t
    have ht := (hsub (mem_range_self t)).2
    constructor
    · intro h
      have hz := he t
      rw [h, ← edgeInterval_single_zero, edgeInterval.symm_apply_apply] at hz
      exact ht (mem_insert_iff.mpr (Or.inl hz.symm))
    · intro h
      have hz := he t
      rw [h, ← edgeInterval_single_one, edgeInterval.symm_apply_apply] at hz
      exact ht (mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr hz.symm)))

end Bolza.CutMeshPlanarNormalRimSlotCoordinates
