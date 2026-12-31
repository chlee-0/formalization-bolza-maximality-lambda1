/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityBridges
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsForest

open CutMeshBase CutMeshPrimal CutMeshDualTree CutMeshDualDeletion CutMeshBoundary
open CutMeshEqualityBridges CutMeshEqualityCount

variable {v e f b : ℕ} {M : SurfaceMesh v e f b}
variable {removed : Finset (Fin e)}

/-- Edges of the cut graph that are to be sewn, leaving all boundary cycles free. -/
def forestEdges (M : SurfaceMesh v e f b) (removed : Finset (Fin e)) : Finset (Fin e) :=
  (Finset.univ \ removed) \ M.boundaryEdges

theorem mem_forestEdges {a : Fin e} :
    a ∈ forestEdges M removed ↔ a ∈ Finset.univ \ removed ∧ a ∉ M.boundaryEdges :=
  Finset.mem_sdiff

theorem kept_eq_boundary_union_forest (T : DualTree M Finset.univ removed) :
    Finset.univ \ removed = M.boundaryEdges ∪ forestEdges M removed := by
  classical
  ext a
  constructor
  · intro ha
    by_cases hb : a ∈ M.boundaryEdges
    · exact Finset.mem_union.mpr (Or.inl hb)
    · exact Finset.mem_union.mpr (Or.inr (mem_forestEdges.mpr ⟨ha, hb⟩))
  · intro ha
    rcases Finset.mem_union.mp ha with hb | hf
    · exact boundary_subset_after_dualTree T hb
    · exact (mem_forestEdges.mp hf).1

private theorem kept_erasure_le {ends : Fin e → Sym2 (Fin v)} {labels kept : Finset (Fin e)}
    (hsub : labels ⊆ kept) {a : Fin e} {u w : Fin v} (hend : ends a = s(u, w)) :
    (primal ends labels).deleteEdges {s(u, w)} ≤ primal ends (kept.erase a) := by
  intro x y hxy
  obtain ⟨hadj, havoid⟩ := SimpleGraph.deleteEdges_adj.mp hxy
  obtain ⟨⟨j, hj, hjends⟩, hne⟩ := primal_adj.mp hadj
  have hja : j ≠ a := by
    intro h
    subst j
    exact havoid (Set.mem_singleton_iff.mpr (hjends.symm.trans hend))
  exact primal_adj.mpr ⟨⟨j, Finset.mem_erase.mpr ⟨hja, hsub hj⟩, hjends⟩, hne⟩

private theorem support_acyclic_of_no_detours {ends : Fin e → Sym2 (Fin v)}
    {labels kept : Finset (Fin e)} (hsub : labels ⊆ kept)
    (hbridge : ∀ a ∈ labels, ∀ u w, ends a = s(u, w) →
      ¬ (primal ends (kept.erase a)).Reachable u w) :
    (primal ends labels).IsAcyclic := by
  apply SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
  intro u w huw
  obtain ⟨⟨a, ha, hend⟩, _⟩ := primal_adj.mp huw
  apply SimpleGraph.isBridge_iff.mpr
  intro hp
  exact hbridge a ha u w hend (SimpleGraph.Reachable.mono (kept_erasure_le hsub hend) hp)

theorem forest_no_loop (T : DualTree M Finset.univ removed)
    (hχ : (v : ℤ) - (e : ℤ) + (f : ℤ) + (b : ℤ) = 2)
    {a : Fin e} (ha : a ∈ forestEdges M removed) (u : Fin v) :
    M.ends a ≠ s(u, u) := by
  intro hend
  obtain ⟨ha', haB⟩ := mem_forestEdges.mp ha
  exact nonboundary_edge_no_detour T hχ ha' haB hend (SimpleGraph.Reachable.refl u)

theorem forest_labels_injective (T : DualTree M Finset.univ removed)
    (hχ : (v : ℤ) - (e : ℤ) + (f : ℤ) + (b : ℤ) = 2) :
    Set.InjOn M.ends (↑(forestEdges M removed) : Set (Fin e)) := by
  intro a ha d hd he
  by_contra hne
  obtain ⟨⟨u, w⟩, hend⟩ := Quot.exists_rep (M.ends a)
  obtain ⟨ha', haB⟩ := mem_forestEdges.mp (show a ∈ forestEdges M removed from ha)
  have hd' := (mem_forestEdges.mp (show d ∈ forestEdges M removed from hd)).1
  have hda : d ≠ a := fun h => hne h.symm
  exact nonboundary_edge_no_detour T hχ ha' haB hend.symm
    (reachable_of_label (Finset.mem_erase.mpr ⟨hda, hd'⟩) (he.symm.trans hend.symm))

theorem forest_acyclic (T : DualTree M Finset.univ removed)
    (hχ : (v : ℤ) - (e : ℤ) + (f : ℤ) + (b : ℤ) = 2) :
    (primal M.ends (forestEdges M removed)).IsAcyclic := by
  refine support_acyclic_of_no_detours (kept := Finset.univ \ removed)
    (fun _ h => (mem_forestEdges.mp h).1) ?_
  intro a ha u w hend
  exact nonboundary_edge_no_detour T hχ (mem_forestEdges.mp ha).1
    (mem_forestEdges.mp ha).2 hend

theorem stripped_isTree (T : DualTree M Finset.univ removed)
    (hχ : (v : ℤ) - (e : ℤ) + (f : ℤ) + (b : ℤ) = 2) :
    (primal M.ends ((Finset.univ \ removed) \ closingEdges M)).IsTree := by
  letI verticesNonempty : Nonempty (Fin v) := M.primalConnected.nonempty
  have hc := preconnected_after_boundary M (Finset.univ \ removed)
    (preconnected_after_dualTree T) (boundary_subset_after_dualTree T)
  refine ⟨SimpleGraph.Connected.mk hc, ?_⟩
  refine support_acyclic_of_no_detours
    (kept := (Finset.univ \ removed) \ closingEdges M) (fun _ h => h) ?_
  intro a ha u w hend hdetour
  apply not_preconnected_after_extra_erasure T hχ ha
  apply preconnected_of_replacements hc
  intro d hd p q hpq
  by_cases hda : d = a
  · subst d
    exact reachable_of_unordered (hpq.symm.trans hend) hdetour
  · exact reachable_of_label (Finset.mem_erase.mpr ⟨hda, hd⟩) hpq

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
