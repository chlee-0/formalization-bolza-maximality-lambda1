/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBridgeParameters
public import Bolza.CutMeshPlanarNormalRim

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalBridgeRim

open Set Topology
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open CutMeshPlanarNormalBridgeParameters CutMeshPlanarNormalRim

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

abbrev RetainedSlot (M : SurfaceMesh v e f b) (removed : Finset (Fin e)) :=
  {p : Fin f × Fin 3 // M.faceEdge p.1 p.2 ∉ removed}

def slotLabel {removed : Finset (Fin e)} (p : RetainedSlot M removed) : Fin e :=
  M.faceEdge p.val.1 p.val.2

def bridgePart (R : CellRealization K M) (removed : Finset (Fin e))
    (a : Fin e) (side : Fin v → Prop) (bank : Bool) : Set (TreeCut R removed) :=
  ⋃ p : RetainedSlot M removed,
    cutSide R removed p.val '' bridgeParameters R a side bank (slotLabel p)

def bridgeMidpoints (R : CellRealization K M) (removed : Finset (Fin e)) (a : Fin e) :
    Set (TreeCut R removed) :=
  {x | ∃ p : RetainedSlot M removed, slotLabel p = a ∧ cutSide R removed p.val midpoint = x}

theorem mem_bridgePart (R : CellRealization K M) (removed : Finset (Fin e))
    (a : Fin e) (side : Fin v → Prop) (bank : Bool) (x : TreeCut R removed) :
    x ∈ bridgePart R removed a side bank ↔
      ∃ (p : RetainedSlot M removed) (t : EdgeDomain),
        t ∈ bridgeParameters R a side bank (slotLabel p) ∧ cutSide R removed p.val t = x := by
  unfold bridgePart
  exact mem_iUnion

theorem bridgePart_closed (R : CellRealization K M) (removed : Finset (Fin e))
    [T2Space (TreeCut R removed)] (a : Fin e) (side : Fin v → Prop) (bank : Bool) :
    IsClosed (bridgePart R removed a side bank) := by
  unfold bridgePart
  apply isClosed_iUnion_of_finite
  intro p
  exact ((bridgeParameters_closed R a side bank (slotLabel p)).isCompact.image
    (cutSide_continuous R removed p.val)).isClosed

theorem bridgeParts_cover (R : CellRealization K M) (removed : Finset (Fin e))
    (a : Fin e) (side : Fin v → Prop) :
    bridgePart R removed a side true ∪ bridgePart R removed a side false = retainedRim R removed := by
  ext x
  constructor
  · intro hx
    rcases (show x ∈ bridgePart R removed a side true ∨
      x ∈ bridgePart R removed a side false from hx) with hx | hx
    · obtain ⟨p, t, _, ht⟩ := (mem_bridgePart R removed a side _ x).mp hx
      exact ⟨p.val, p.property, t, ht⟩
    · obtain ⟨p, t, _, ht⟩ := (mem_bridgePart R removed a side _ x).mp hx
      exact ⟨p.val, p.property, t, ht⟩
  · rintro ⟨p, hp, t, rfl⟩
    let q : RetainedSlot M removed := ⟨p, hp⟩
    rcases bridgeParameters_cover R a side (slotLabel q) t with h | h
    · exact Or.inl ((mem_bridgePart R removed a side true _).mpr ⟨q, t, h, rfl⟩)
    · exact Or.inr ((mem_bridgePart R removed a side false _).mpr ⟨q, t, h, rfl⟩)

end Bolza.CutMeshPlanarNormalBridgeRim
