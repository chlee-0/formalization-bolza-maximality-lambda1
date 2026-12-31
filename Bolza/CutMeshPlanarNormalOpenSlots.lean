/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalSlotAngle

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalOpenSlots

open Set Metric Topology Convexity
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedTransport
open PaperSkeleton.BersDraft.CutMeshEqualityPantsRoundRim
open PaperSkeleton.BersDraft.CutMeshEqualityPantsTreeMarks
open CutMeshPlanarNormalRim CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalRimEndpoints
open CutMeshPlanarNormalSlotAngle CutMeshPlanarNormalMarkedCircle CutMeshPlanarNormalBridgeParameters

local notation "edgeMidpoint" => CutMeshPlanarNormalBridgeParameters.midpoint

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

/-- The range of one retained slot, with its two ends removed. -/
def openRimSlot (R : CellRealization K M) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p : RetainedSlot M removed) : Set Rim :=
  range (rimSlot R E hE p) \
    {rimSlot R E hE p (StdSimplex.single 0), rimSlot R E hE p (StdSimplex.single 1)}

theorem isOpen_openRimSlot (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p : RetainedSlot M removed) : IsOpen (openRimSlot R E hE p) := by
  obtain ⟨c, _, hcover, hmeet⟩ := exists_complementary_slot_arc R D E hE p
  have he : openRimSlot R E hE p = (range c)ᶜ := by
    ext z
    constructor
    · intro hz hc
      apply hz.2
      rw [← hmeet]
      exact ⟨hz.1, hc⟩
    · intro hz
      have hc : z ∈ range (rimSlot R E hE p) ∪ range c := by
        rw [hcover]
        exact mem_univ _
      refine ⟨hc.resolve_right hz, ?_⟩
      intro hp
      rw [← hmeet] at hp
      exact hz hp.2
  rw [he]
  exact (isCompact_range c.continuous).isClosed.isOpen_compl

theorem midpoint_mem_openRimSlot (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p : RetainedSlot M removed) : rimSlot R E hE p edgeMidpoint ∈ openRimSlot R E hE p := by
  refine ⟨mem_range_self _, ?_⟩
  intro h
  have hi := rimSlot_injective R D E hE p
  rcases mem_insert_iff.mp h with h₀ | h₁
  · exact midpoint_ne_endpoint 0 (hi h₀)
  · exact midpoint_ne_endpoint 1 (hi (mem_singleton_iff.mp h₁))

theorem openRimSlot_pairwise_disjoint (R : CellRealization K M) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed) :
    Pairwise fun p q : RetainedSlot M removed => Disjoint (openRimSlot R E hE p) (openRimSlot R E hE q) := by
  intro p q hpq
  apply Set.disjoint_left.mpr
  intro z hz hw
  obtain ⟨s, hs⟩ := hz.1
  obtain ⟨t, ht⟩ := hw.1
  have hs₀ : edgeInterval s ≠ 0 := by
    intro h
    have he := edgeInterval.injective (h.trans edgeInterval_single_zero.symm)
    exact hz.2 (mem_insert_iff.mpr (Or.inl (hs.symm.trans (congrArg (rimSlot R E hE p) he))))
  have hs₁ : edgeInterval s ≠ 1 := by
    intro h
    have he := edgeInterval.injective (h.trans edgeInterval_single_one.symm)
    exact hz.2 (mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr
      (hs.symm.trans (congrArg (rimSlot R E hE p) he)))))
  have he := (rimSlot_eq_iff_cutSide_eq R E hE p q s t).mp (hs.trans ht.symm)
  have he' : cutSide R removed p.val (edgeInterval.symm (edgeInterval s)) = cutSide R removed q.val t := by
    rwa [edgeInterval.symm_apply_apply]
  exact hpq (Subtype.ext (cutSide_open_disjoint R p.property hs₀ hs₁ t he'))

end Bolza.CutMeshPlanarNormalOpenSlots
