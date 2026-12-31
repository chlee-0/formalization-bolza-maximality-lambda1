/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBoundaryEndCoordinates
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsTreeMarks
import all Bolza.CutMeshPlanarNormalPairMidpoints

@[expose] public section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalOpenSewingFibres

open Set Topology
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsZip
open PaperSkeleton.BersDraft.CutMeshEqualityPantsTreeMarks PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalBoundaryEndCoordinates CutMeshPlanarNormalPairMidpoints

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

private theorem forest_step_symm (R : CellRealization K M) {x y : TreeCut R removed}
    (h : forestIdentification R removed x y) : forestIdentification R removed y x := by
  obtain ⟨p, q, t, hp, he, hx, hy⟩ := h
  exact ⟨q, p, t, he ▸ hp, he.symm, hy, hx⟩

private theorem forest_step_open_slot (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (a : Fin e) {s : unitInterval} (h₀ : s ≠ 0) (h₁ : s ≠ 1)
    {x y : TreeCut R removed} (h : forestIdentification R removed x y)
    (hx : ∃ p : RetainedSlot M removed, slotLabel p = a ∧ x = cutSide R removed p.val (edgeInterval.symm s)) :
    ∃ p : RetainedSlot M removed, slotLabel p = a ∧ y = cutSide R removed p.val (edgeInterval.symm s) := by
  obtain ⟨j, hja, hj⟩ := hx
  obtain ⟨p, q, t, hpf, hpq, hpx, hqy⟩ := h
  have he := hj.symm.trans hpx
  have hjp : j.val = p := cutSide_open_disjoint R j.property h₀ h₁ t he
  have ht : edgeInterval.symm s = t :=
    (cutSide_closedEmbedding R D p).injective (by simpa only [hjp] using he)
  have hpn := (Finset.mem_sdiff.mp (mem_forestEdges.mp hpf).1).2
  have hqn : M.faceEdge q.1 q.2 ∉ removed := hpq ▸ hpn
  have hpa : M.faceEdge p.1 p.2 = a := by
    change M.faceEdge j.val.1 j.val.2 = a at hja
    simpa only [hjp] using hja
  exact ⟨⟨q, hqn⟩, hpq.symm.trans hpa, hqy.trans (congrArg (cutSide R removed q) ht.symm)⟩

private theorem open_slot_chain_iff (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (a : Fin e) {s : unitInterval} (h₀ : s ≠ 0) (h₁ : s ≠ 1) {x y : TreeCut R removed}
    (h : Relation.EqvGen (forestIdentification R removed) x y) :
    (∃ p : RetainedSlot M removed, slotLabel p = a ∧ x = cutSide R removed p.val (edgeInterval.symm s)) ↔
    (∃ p : RetainedSlot M removed, slotLabel p = a ∧ y = cutSide R removed p.val (edgeInterval.symm s)) := by
  induction h with
  | rel x y h => exact ⟨forest_step_open_slot R D a h₀ h₁ h,
      forest_step_open_slot R D a h₀ h₁ (forest_step_symm R h)⟩
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The sewn fibre over an open forest-edge parameter has exactly the
two specified slot representatives, with that original parameter. -/
theorem paired_open_fibre_iff (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (p q : RetainedSlot M removed) (hpq : p ≠ q) (he : slotLabel p = slotLabel q)
    (ha : slotLabel p ∈ forestEdges M removed) {s : unitInterval} (h₀ : s ≠ 0) (h₁ : s ≠ 1)
    (y : TreeCut R removed) :
    Quot.mk (forestIdentification R removed) (cutSide R removed p.val (edgeInterval.symm s)) =
      Quot.mk (forestIdentification R removed) y ↔
      y = cutSide R removed p.val (edgeInterval.symm s) ∨
      y = cutSide R removed q.val (edgeInterval.symm s) := by
  constructor
  · intro h
    obtain ⟨j, hj, hy⟩ := (open_slot_chain_iff R D (slotLabel p) h₀ h₁ (Quot.eqvGen_exact h)).mp ⟨p, rfl, rfl⟩
    rcases pair_slot_cases hpq he ha hj with hc | hc
    · exact Or.inl (hy.trans (congrArg (fun k => cutSide R removed k (edgeInterval.symm s)) hc))
    · exact Or.inr (hy.trans (congrArg (fun k => cutSide R removed k (edgeInterval.symm s)) hc))
  · rintro (rfl | rfl)
    · rfl
    · exact Quot.sound ⟨p.val, q.val, edgeInterval.symm s, ha, he, rfl, rfl⟩

/-- The open points of a cuff slot keep their singleton fibres. -/
theorem cuff_open_fibre_iff (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (p : RetainedSlot M removed) (hp : slotLabel p ∈ M.boundaryEdges)
    {s : unitInterval} (h₀ : s ≠ 0) (h₁ : s ≠ 1) (y : TreeCut R removed) :
    Quot.mk (forestIdentification R removed) (cutSide R removed p.val (edgeInterval.symm s)) =
      Quot.mk (forestIdentification R removed) y ↔ y = cutSide R removed p.val (edgeInterval.symm s) := by
  constructor
  · intro h
    obtain ⟨q, hq, hy⟩ := (open_slot_chain_iff R D (slotLabel p) h₀ h₁ (Quot.eqvGen_exact h)).mp ⟨p, rfl, rfl⟩
    obtain ⟨j, _, hj⟩ := exists_unique_boundary_slot D hp
    have he : q = p := (hj q hq).trans (hj p rfl).symm
    simpa only [he] using hy
  · rintro rfl
    rfl

end Bolza.CutMeshPlanarNormalOpenSewingFibres
