/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBridgeWitnesses
public import Bolza.CutMeshPlanarNormalRimPuncture

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalBridgeDistinct

open Set Topology
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open CutMeshPlanarNormalRim CutMeshPlanarNormalRimPuncture
open CutMeshPlanarNormalBridgeParameters CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalBridgeOverlap CutMeshPlanarNormalBridgePartition CutMeshPlanarNormalBridgeWitnesses

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

/-- If the two midpoint occurrences were the same point, the clopen
partition would disconnect a disk rim punctured at only one point. -/
theorem exists_distinct_bridge_midpoints_of_upstream (R : CellRealization K M)
    {removed : Finset (Fin e)} (D : DualTree M Finset.univ removed)
    (hχ : (v : ℤ) - (e : ℤ) + (f : ℤ) + (b : ℤ) = 2) (a : Fin e)
    (ha : a ∈ forestEdges M removed) (hd : MarkedDisk R removed) :
    ∃ p q : RetainedSlot M removed, p ≠ q ∧
      cutSide R removed p.val midpoint ≠ cutSide R removed q.val midpoint ∧
      bridgeMidpoints R removed a = {cutSide R removed p.val midpoint, cutSide R removed q.val midpoint} := by
  obtain ⟨side, hzero, hone, hslot, _⟩ := exists_bridge_rim_partition R D hχ a ha hd
  obtain ⟨p, q, hpq, hm⟩ := exists_bridge_midpoint_slots R ha
  refine ⟨p, q, hpq, ?_, hm⟩
  intro he
  have hsingle : bridgeMidpoints R removed a = {cutSide R removed p.val midpoint} := by
    rw [hm, ← he] <;> simp
  let W := retainedRim R removed \ bridgeMidpoints R removed a
  let U := bridgePart R removed a side true
  let V := bridgePart R removed a side false
  have hpre : IsPreconnected W := by
    dsimp only [W]
    rw [hsingle]
    exact cut_rim_puncture_preconnected_of_upstream R removed hd _
      ⟨p.val, p.property, midpoint, rfl⟩
  obtain ⟨E, _⟩ := hd
  letI bridgeCutT2 : T2Space (TreeCut R removed) := E.isEmbedding.t2Space
  have hcov : W ⊆ U ∪ V := by
    intro x hx
    change x ∈ bridgePart R removed a side true ∪ bridgePart R removed a side false
    rw [bridgeParts_cover]
    exact hx.1
  have hdis : W ∩ (U ∩ V) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro x ⟨hx, huv⟩
    exact hx.2 (bridgeParts_overlap R removed a side hzero hone hslot huv)
  obtain ⟨hnu, hnv⟩ := bridge_parts_nonempty R a ha side hzero hone
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hpre U V
    (bridgePart_closed R removed a side true) (bridgePart_closed R removed a side false)
    hcov hdis with hu | hv
  · obtain ⟨y, hy, hyV⟩ := hnv
    exact hy.2 (bridgeParts_overlap R removed a side hzero hone hslot ⟨hu hy, hyV⟩)
  · obtain ⟨y, hy, hyU⟩ := hnu
    exact hy.2 (bridgeParts_overlap R removed a side hzero hone hslot ⟨hyU, hv hy⟩)

theorem other_paired_midpoints_same_part (R : CellRealization K M) {removed : Finset (Fin e)}
    (a : Fin e) (side : Fin v → Prop)
    (hzero : side (R.edgeCorner a 0)) (hone : ¬ side (R.edgeCorner a 1))
    (hs : ∀ p : RetainedSlot M removed, slotLabel p = a ∨
      (side (R.edgeCorner (slotLabel p) 0) ↔ side (R.edgeCorner (slotLabel p) 1)))
    (p q : RetainedSlot M removed) (he : slotLabel p = slotLabel q) (hp : slotLabel p ≠ a) :
    cutSide R removed p.val midpoint ∈ bridgePart R removed a side true ↔
      cutSide R removed q.val midpoint ∈ bridgePart R removed a side true := by
  have hq : slotLabel q ≠ a := he ▸ hp
  have hp' := other_slot_mem_bridgePart R a side hzero hone hs p hp midpoint
    (other_midpoint_off_bridge R a p hp)
  have hq' := other_slot_mem_bridgePart R a side hzero hone hs q hq midpoint
    (other_midpoint_off_bridge R a q hq)
  have hcolor : side (R.edgeCorner (slotLabel p) 0) ↔ side (R.edgeCorner (slotLabel q) 0) := by
    rw [he]
  exact hp'.trans (hcolor.trans hq'.symm)

end Bolza.CutMeshPlanarNormalBridgeDistinct
