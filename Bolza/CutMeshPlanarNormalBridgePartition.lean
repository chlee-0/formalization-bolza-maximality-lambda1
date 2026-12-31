/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBridgeOverlap
public import Bolza.CutMeshPlanarNormalBridges

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalBridgePartition

open Set Topology
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open CutMeshPlanarNormalRim CutMeshPlanarNormalBridges
open CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalBridgeOverlap
open CutMeshPlanarNormalBridgeParameters CutMeshPlanarNormalSlots

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

theorem bridgePart_clopen_off_midpoints (R : CellRealization K M) (removed : Finset (Fin e))
    [T2Space (TreeCut R removed)] (a : Fin e) (side : Fin v → Prop)
    (hzero : side (R.edgeCorner a 0)) (hone : ¬ side (R.edgeCorner a 1))
    (hs : ∀ p : RetainedSlot M removed, slotLabel p = a ∨
      (side (R.edgeCorner (slotLabel p) 0) ↔ side (R.edgeCorner (slotLabel p) 1))) :
    IsClopen ((Subtype.val : ↥(retainedRim R removed \ bridgeMidpoints R removed a) → TreeCut R removed)
      ⁻¹' bridgePart R removed a side true) := by
  let W : Set (TreeCut R removed) := retainedRim R removed \ bridgeMidpoints R removed a
  let U : Set (↥W) := Subtype.val ⁻¹' bridgePart R removed a side true
  let V : Set (↥W) := Subtype.val ⁻¹' bridgePart R removed a side false
  have hcompl : Uᶜ = V := by
    ext x
    constructor
    · intro hx
      have hc : x.val ∈ bridgePart R removed a side true ∪ bridgePart R removed a side false := by
        rw [bridgeParts_cover]
        exact x.property.1
      exact (show x.val ∈ bridgePart R removed a side true ∨
        x.val ∈ bridgePart R removed a side false from hc).resolve_left hx
    · intro hx hU
      exact x.property.2 (bridgeParts_overlap R removed a side hzero hone hs ⟨hU, hx⟩)
  have hcU : IsClosed U := (bridgePart_closed R removed a side true).preimage continuous_subtypeVal
  have hcV : IsClosed V := (bridgePart_closed R removed a side false).preimage continuous_subtypeVal
  exact ⟨hcU, isClosed_compl_iff.mp (hcompl.symm ▸ hcV)⟩

/-- Use the actual mesh bridge to obtain the clopen partition on the
cut rim with its two midpoint occurrences removed. -/
theorem exists_bridge_rim_partition (R : CellRealization K M) {removed : Finset (Fin e)}
    (D : DualTree M Finset.univ removed) (hχ : (v : ℤ) - (e : ℤ) + (f : ℤ) + (b : ℤ) = 2)
    (a : Fin e) (ha : a ∈ forestEdges M removed) (hd : MarkedDisk R removed) :
    ∃ side : Fin v → Prop, side (R.edgeCorner a 0) ∧ ¬ side (R.edgeCorner a 1) ∧
      (∀ p : RetainedSlot M removed, slotLabel p = a ∨
        (side (R.edgeCorner (slotLabel p) 0) ↔ side (R.edgeCorner (slotLabel p) 1))) ∧
      IsClopen ((Subtype.val :
        ↥(retainedRim R removed \ bridgeMidpoints R removed a) → TreeCut R removed)
          ⁻¹' bridgePart R removed a side true) := by
  obtain ⟨E, _⟩ := hd
  letI bridgeCutT2 : T2Space (TreeCut R removed) := E.isEmbedding.t2Space
  obtain ⟨side, hzero, hone, hs⟩ := bridge_sides D hχ ha (R.edgeEnds a)
  have hslot (p : RetainedSlot M removed) : slotLabel p = a ∨
      (side (R.edgeCorner (slotLabel p) 0) ↔ side (R.edgeCorner (slotLabel p) 1)) := by
    by_cases he : slotLabel p = a
    · exact Or.inl he
    · have hp : slotLabel p ∈ (Finset.univ \ removed).erase a :=
        Finset.mem_erase.mpr ⟨he, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, p.property⟩⟩
      exact Or.inr (hs _ hp _ _ (R.edgeEnds (slotLabel p)))
  exact ⟨side, hzero, hone, hslot, bridgePart_clopen_off_midpoints R removed a side hzero hone hslot⟩

/-- Away from the removed midpoints, the color of every other slot is
determined by its edge label, with its common parameter unchanged. -/
theorem other_slot_mem_bridgePart (R : CellRealization K M) {removed : Finset (Fin e)} (a : Fin e)
    (side : Fin v → Prop) (hzero : side (R.edgeCorner a 0)) (hone : ¬ side (R.edgeCorner a 1))
    (hs : ∀ p : RetainedSlot M removed, slotLabel p = a ∨
      (side (R.edgeCorner (slotLabel p) 0) ↔ side (R.edgeCorner (slotLabel p) 1)))
    (p : RetainedSlot M removed)
    (hp : slotLabel p ≠ a) (t : EdgeDomain)
    (ht : cutSide R removed p.val t ∉ bridgeMidpoints R removed a) :
    cutSide R removed p.val t ∈ bridgePart R removed a side true ↔ side (R.edgeCorner (slotLabel p) 0) := by
  classical
  constructor
  · intro h
    by_contra hc
    have hn : t ∈ bridgeParameters R a side false (slotLabel p) := by
      simp [bridgeParameters, hp, hc]
    have hv := (mem_bridgePart R removed a side false _).mpr ⟨p, t, hn, rfl⟩
    exact ht (bridgeParts_overlap R removed a side hzero hone hs ⟨h, hv⟩)
  · intro h
    have hy : t ∈ bridgeParameters R a side true (slotLabel p) := by
      simp [bridgeParameters, hp, h]
    exact (mem_bridgePart R removed a side true _).mpr ⟨p, t, hy, rfl⟩

theorem exists_bridge_midpoint_slots (R : CellRealization K M) {removed : Finset (Fin e)}
    {a : Fin e} (ha : a ∈ forestEdges M removed) :
    ∃ p q : RetainedSlot M removed, p ≠ q ∧
      bridgeMidpoints R removed a = {cutSide R removed p.val midpoint, cutSide R removed q.val midpoint} := by
  obtain ⟨p, q, hpq, hslots⟩ := exists_pair_slots ha
  have hpn := (Finset.mem_sdiff.mp (mem_forestEdges.mp ha).1).2
  have hp := (hslots p).mpr (Or.inl rfl)
  have hq := (hslots q).mpr (Or.inr rfl)
  let ps : RetainedSlot M removed := ⟨p, hp.symm ▸ hpn⟩
  let qs : RetainedSlot M removed := ⟨q, hq.symm ▸ hpn⟩
  refine ⟨ps, qs, fun h => hpq (congrArg (fun r : RetainedSlot M removed => r.val) h), ?_⟩
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases (hslots s.val).mp hs with he | he
    · exact mem_insert_iff.mpr (Or.inl (congrArg (fun t => cutSide R removed t midpoint) he))
    · exact mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr
        (congrArg (fun t => cutSide R removed t midpoint) he)))
  · intro hx
    rcases mem_insert_iff.mp hx with he | he
    · exact ⟨ps, hp, he.symm⟩
    · exact ⟨qs, hq, (mem_singleton_iff.mp he).symm⟩

end Bolza.CutMeshPlanarNormalBridgePartition
