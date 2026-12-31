/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBridgeRim
public import Bolza.CutMeshPlanarNormalEndpoint
public import Bolza.CutMeshPlanarNormalSlots
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalBridgeOverlap

open Set Topology Convexity
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open CutMeshPlanarNormalBridgeParameters CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalEndpoint CutMeshPlanarNormalSlots

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

private theorem endpoint_not_open (j : Fin 2) :
    (StdSimplex.single j : EdgeDomain) ∉ positiveWeights := by
  intro h
  fin_cases j
  · have hp := h (1 : Fin 2)
    simpa [StdSimplex.weights_single, Finsupp.single_apply] using hp
  · have hp := h (0 : Fin 2)
    simpa [StdSimplex.weights_single, Finsupp.single_apply] using hp

private theorem opposite_endpoints_ne (R : CellRealization K M) (a : Fin e)
    (side : Fin v → Prop) (hzero : side (R.edgeCorner a 0)) (hone : ¬ side (R.edgeCorner a 1))
    {p q : RetainedSlot M removed} {i j : Fin 2}
    (hp : slotLabel p = a ∨ (side (R.edgeCorner (slotLabel p) 0) ↔ side (R.edgeCorner (slotLabel p) 1)))
    (hq : slotLabel q = a ∨ (side (R.edgeCorner (slotLabel q) 0) ↔ side (R.edgeCorner (slotLabel q) 1)))
    (ht : StdSimplex.single i ∈ bridgeParameters R a side true (slotLabel p))
    (hu : StdSimplex.single j ∈ bridgeParameters R a side false (slotLabel q)) :
    R.edgeMap (slotLabel p) (StdSimplex.single i) ≠ R.edgeMap (slotLabel q) (StdSimplex.single j) := by
  intro h
  rw [R.edgeVertex, R.edgeVertex] at h
  have hv := realized_vertex_injective R h
  have hleft := (endpoint_mem_bridgeParameters R a side hzero hone _ hp true i).mp ht
  have hright := (endpoint_mem_bridgeParameters R a side hzero hone _ hq false j).mp hu
  exact Bool.noConfusion (hright.mp (hv ▸ hleft.mpr rfl))

private theorem common_open_point_at_midpoint (R : CellRealization K M) (a : Fin e)
    (side : Fin v → Prop) {p q : RetainedSlot M removed} {s t : EdgeDomain}
    (hs : s ∈ positiveWeights) (ht : t ∈ positiveWeights)
    (hp : s ∈ bridgeParameters R a side true (slotLabel p))
    (hq : t ∈ bridgeParameters R a side false (slotLabel q))
    (he : cutSide R removed p.val s = cutSide R removed q.val t) :
    cutSide R removed p.val s ∈ bridgeMidpoints R removed a := by
  have hl : slotLabel p = slotLabel q := label_eq_of_open_side_meet R hs ht he
  have hv : R.edgeMap (slotLabel p) s = R.edgeMap (slotLabel q) t := by
    simpa only [cutPoint_cutSide, slotLabel] using congrArg (cutPoint R removed) he
  rw [← hl] at hv hq
  obtain rfl := R.edgeInjOn _ hs ht hv
  obtain ⟨ha, hm⟩ := bridgeParameters_overlap R a side hp hq
  exact ⟨p, ha, congrArg (cutSide R removed p.val) hm.symm⟩

/-- The two closed parts of the cut rim have no common point away from
the two slot midpoints of the specified bridge. -/
theorem bridgeParts_overlap (R : CellRealization K M) (removed : Finset (Fin e)) (a : Fin e)
    (side : Fin v → Prop) (hzero : side (R.edgeCorner a 0)) (hone : ¬ side (R.edgeCorner a 1))
    (hs : ∀ p : RetainedSlot M removed, slotLabel p = a ∨
      (side (R.edgeCorner (slotLabel p) 0) ↔ side (R.edgeCorner (slotLabel p) 1))) :
    bridgePart R removed a side true ∩ bridgePart R removed a side false ⊆
      bridgeMidpoints R removed a := by
  rintro x ⟨hx, hy⟩
  obtain ⟨p, s, hp, rfl⟩ := (mem_bridgePart R removed a side true x).mp hx
  obtain ⟨q, t, hq, h⟩ := (mem_bridgePart R removed a side false _).mp hy
  have hv : R.edgeMap (slotLabel p) s = R.edgeMap (slotLabel q) t := by
    simpa only [cutPoint_cutSide, slotLabel] using congrArg (cutPoint R removed) h.symm
  rcases edge_positive_or_vertex s with hpos | ⟨i, rfl⟩
  · rcases edge_positive_or_vertex t with hpos' | ⟨j, rfl⟩
    · exact common_open_point_at_midpoint R a side hpos hpos' hp hq h.symm
    · rw [R.edgeVertex] at hv
      obtain ⟨i, rfl⟩ := parameter_is_endpoint_of_vertex R hv
      exact (endpoint_not_open i hpos).elim
  · have hv' := hv
    rw [R.edgeVertex] at hv'
    obtain ⟨j, rfl⟩ := parameter_is_endpoint_of_vertex R hv'.symm
    exact (opposite_endpoints_ne R a side hzero hone (hs p) (hs q) hp hq hv).elim

end Bolza.CutMeshPlanarNormalBridgeOverlap
