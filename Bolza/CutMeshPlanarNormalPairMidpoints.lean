/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBridgePartition
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsTreeMarks
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalPairMidpoints

open Set Topology
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open PaperSkeleton.BersDraft.CutMeshEqualityPantsTreeMarks
open CutMeshPlanarNormalBridgeParameters CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalSlots

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

theorem cut_midpoint_injective (R : CellRealization K M) :
    Function.Injective (fun p : RetainedSlot M removed => cutSide R removed p.val midpoint) := by
  intro p q h
  let s : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have h₀ : s ≠ 0 := by
    intro he
    have hv := congrArg (fun z : unitInterval => z.val) he
    change (1 / 2 : ℝ) = 0 at hv
    norm_num at hv
  have h₁ : s ≠ 1 := by
    intro he
    have hv := congrArg (fun z : unitInterval => z.val) he
    change (1 / 2 : ℝ) = 1 at hv
    norm_num at hv
  exact Subtype.ext (cutSide_open_disjoint (removed := removed) R
    (p := p.val) (q := q.val) p.property (s := s) h₀ h₁ midpoint h)

private theorem pair_slot_cases {p q : RetainedSlot M removed}
    (hpq : p ≠ q) (he : slotLabel p = slotLabel q) (ha : slotLabel p ∈ forestEdges M removed)
    {r : RetainedSlot M removed} (hr : slotLabel r = slotLabel p) : r.val = p.val ∨ r.val = q.val := by
  obtain ⟨u, w, _, hslots⟩ := exists_pair_slots ha
  have hp : p.val = u ∨ p.val = w := (hslots p.val).mp rfl
  have hq : q.val = u ∨ q.val = w := (hslots q.val).mp he.symm
  have hv : r.val = u ∨ r.val = w := (hslots r.val).mp hr
  have hn : p.val ≠ q.val := fun h => hpq (Subtype.ext h)
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact (hn (hp.trans hq.symm)).elim
  · simpa only [hp, hq] using hv
  · simpa only [hp, hq, or_comm] using hv
  · exact (hn (hp.trans hq.symm)).elim

theorem bridge_midpoints_eq_pair (R : CellRealization K M) {p q : RetainedSlot M removed}
    (hpq : p ≠ q) (he : slotLabel p = slotLabel q) (ha : slotLabel p ∈ forestEdges M removed) :
    bridgeMidpoints R removed (slotLabel p) =
      {cutSide R removed p.val midpoint, cutSide R removed q.val midpoint} := by
  ext x
  constructor
  · rintro ⟨r, hr, rfl⟩
    rcases pair_slot_cases hpq he ha hr with hv | hv
    · rw [hv]
      exact mem_insert _ _
    · rw [hv]
      exact mem_insert_of_mem _ (mem_singleton _)
  · intro hx
    rcases mem_insert_iff.mp hx with h | h
    · exact ⟨p, rfl, h.symm⟩
    · exact ⟨q, he.symm, (mem_singleton_iff.mp h).symm⟩

end Bolza.CutMeshPlanarNormalPairMidpoints
