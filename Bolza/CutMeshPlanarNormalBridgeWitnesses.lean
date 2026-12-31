/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBridgePartition

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalBridgeWitnesses

open Set Topology Convexity
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open CutMeshPlanarNormalBridgeParameters CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalEndpoint CutMeshPlanarNormalRim CutMeshPlanarNormalSlots

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

theorem endpoint_off_bridge_midpoints (R : CellRealization K M) (a : Fin e)
    (p : RetainedSlot M removed) (j : Fin 2) :
    cutSide R removed p.val (StdSimplex.single j) ∉ bridgeMidpoints R removed a := by
  rintro ⟨q, _, he⟩
  have hv := congrArg (cutPoint R removed) he
  rw [cutPoint_cutSide, cutPoint_cutSide, R.edgeVertex] at hv
  obtain ⟨i, hi⟩ := parameter_is_endpoint_of_vertex R hv
  exact midpoint_ne_endpoint i hi

theorem other_midpoint_off_bridge (R : CellRealization K M) (a : Fin e)
    (p : RetainedSlot M removed) (hp : slotLabel p ≠ a) :
    cutSide R removed p.val midpoint ∉ bridgeMidpoints R removed a := by
  rintro ⟨q, hq, he⟩
  have h : slotLabel q = slotLabel p := label_eq_of_open_side_meet R midpoint_open midpoint_open he
  exact hp (h.symm.trans hq)

theorem bridge_parts_nonempty (R : CellRealization K M) (a : Fin e)
    (ha : a ∈ forestEdges M removed) (side : Fin v → Prop)
    (hzero : side (R.edgeCorner a 0)) (hone : ¬ side (R.edgeCorner a 1)) :
    ((retainedRim R removed \ bridgeMidpoints R removed a) ∩
      bridgePart R removed a side true).Nonempty ∧
    ((retainedRim R removed \ bridgeMidpoints R removed a) ∩
      bridgePart R removed a side false).Nonempty := by
  obtain ⟨p, _, _, hp⟩ := exists_pair_slots ha
  have hlabel := (hp p).mpr (Or.inl rfl)
  have hl := (Finset.mem_sdiff.mp (mem_forestEdges.mp ha).1).2
  let s : RetainedSlot M removed := ⟨p, hlabel.symm ▸ hl⟩
  have hs : slotLabel s = a := hlabel
  have hmem (j : Fin 2) : cutSide R removed p (StdSimplex.single j) ∈
      retainedRim R removed \ bridgeMidpoints R removed a :=
    ⟨⟨p, s.property, StdSimplex.single j, rfl⟩, endpoint_off_bridge_midpoints R a s j⟩
  have hp₀ : StdSimplex.single 0 ∈ bridgeParameters R a side true (slotLabel s) :=
    (endpoint_mem_bridgeParameters R a side hzero hone _ (Or.inl hs) true 0).mpr
      ⟨fun _ => rfl, fun _ => hs.symm ▸ hzero⟩
  have hp₁ : StdSimplex.single 1 ∈ bridgeParameters R a side false (slotLabel s) :=
    (endpoint_mem_bridgeParameters R a side hzero hone _ (Or.inl hs) false 1).mpr
      ⟨fun h => (hone (hs ▸ h)).elim, fun h => by cases h⟩
  exact ⟨⟨_, hmem 0, (mem_bridgePart R removed a side true _).mpr ⟨s, _, hp₀, rfl⟩⟩,
    ⟨_, hmem 1, (mem_bridgePart R removed a side false _).mpr ⟨s, _, hp₁, rfl⟩⟩⟩

end Bolza.CutMeshPlanarNormalBridgeWitnesses
