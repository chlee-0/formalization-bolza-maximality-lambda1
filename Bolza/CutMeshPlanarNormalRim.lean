/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsZip
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedTransport
import Mathlib.Logic.Relation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalRim

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsZip
open PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

/-- The points on sides left after the dual-tree cut. Slot parameters
are measured on their common realized edges. -/
def retainedRim (R : CellRealization K M) (removed : Finset (Fin e)) :
    Set (TreeCut R removed) :=
  {x | ∃ (p : Fin f × Fin 3), M.faceEdge p.1 p.2 ∉ removed ∧
    ∃ t : EdgeDomain, cutSide R removed p t = x}

/-- The rim conclusion required from the dual-tree induction. -/
def MarkedDisk (R : CellRealization K M) (removed : Finset (Fin e)) : Prop :=
  ∃ E : TreeCut R removed ≃ₜ Disk,
    ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔
      ∃ (p : Fin f × Fin 3), M.faceEdge p.1 p.2 ∉ removed ∧
        ∃ t : EdgeDomain, cutSide R removed p t = x

theorem forest_pair_on_rim (R : CellRealization K M) (removed : Finset (Fin e))
    {x y : TreeCut R removed} (h : forestIdentification R removed x y) :
    x ∈ retainedRim R removed ∧ y ∈ retainedRim R removed := by
  obtain ⟨p, q, t, ha, he, hx, hy⟩ := h
  have hp := (Finset.mem_sdiff.mp (mem_forestEdges.mp ha).1).2
  exact ⟨⟨p, hp, t, hx.symm⟩, ⟨q, he ▸ hp, t, hy.symm⟩⟩

private theorem eq_or_on_rim {α : Type} {r : α → α → Prop} {s : Set α}
    (hr : ∀ ⦃a b⦄, r a b → a ∈ s ∧ b ∈ s) {x y : α}
    (h : Relation.EqvGen r x y) : x = y ∨ x ∈ s ∧ y ∈ s := by
  induction h with
  | rel a b hab => exact Or.inr (hr hab)
  | refl a => exact Or.inl rfl
  | symm a b _ ih => exact ih.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
  | trans a b c _ _ hab hbc =>
      rcases hab with he | ⟨ha, hb⟩
      · exact he.symm ▸ hbc
      · rcases hbc with he | ⟨_, hc⟩
        · exact Or.inr ⟨ha, he ▸ hb⟩
        · exact Or.inr ⟨ha, hc⟩

/-- Every nontrivial fibre of the actual forest sewing stays on retained
side occurrences, including at the vertices. -/
theorem forest_fibre_eq_or_on_rim (R : CellRealization K M) (removed : Finset (Fin e))
    {x y : TreeCut R removed}
    (h : Quot.mk (forestIdentification R removed) x = Quot.mk (forestIdentification R removed) y) :
    x = y ∨ x ∈ retainedRim R removed ∧ y ∈ retainedRim R removed :=
  eq_or_on_rim (r := forestIdentification R removed) (s := retainedRim R removed)
    (fun {a b} hab => forest_pair_on_rim R removed (x := a) (y := b) hab)
    (Quot.eqvGen_exact h)

/-- This is the marked disk boundary condition used for the forest
sewing. It applies to a generator in the original parameter. -/
theorem forest_pair_on_disk_boundary_of_upstream
    (R : CellRealization K M) (removed : Finset (Fin e)) (hd : MarkedDisk R removed) :
    ∃ E : TreeCut R removed ≃ₜ Disk, ∀ x y : TreeCut R removed,
      forestIdentification R removed x y →
        (E x).val ∈ sphere (0 : Plane) 1 ∧ (E y).val ∈ sphere (0 : Plane) 1 := by
  obtain ⟨E, hE⟩ := hd
  exact ⟨E, fun x y h =>
    ⟨(hE x).mpr (forest_pair_on_rim R removed h).1,
     (hE y).mpr (forest_pair_on_rim R removed h).2⟩⟩

end Bolza.CutMeshPlanarNormalRim
