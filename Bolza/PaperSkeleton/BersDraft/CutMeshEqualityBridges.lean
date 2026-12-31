/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityCount

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityBridges

open CutMeshBase CutMeshPrimal CutMeshDualTree CutMeshDualDeletion CutMeshBoundary
open CutMeshEqualityCount

variable {v e f b : ℕ} {M : SurfaceMesh v e f b}
variable {removed : Finset (Fin e)}

/-- In the equality case a nonboundary edge of the graph left by the
dual-tree cut has no alternate path between its endpoints. The boundary
cycles are still present in this graph. -/
theorem nonboundary_edge_no_detour (T : DualTree M Finset.univ removed)
    (hχ : (v : ℤ) - (e : ℤ) + (f : ℤ) + (b : ℤ) = 2)
    {a : Fin e} (ha : a ∈ Finset.univ \ removed) (haB : a ∉ M.boundaryEdges)
    {u w : Fin v} (hend : M.ends a = s(u, w)) :
    ¬ (primal M.ends ((Finset.univ \ removed).erase a)).Reachable u w := by
  let kept : Finset (Fin e) := Finset.univ \ removed
  intro hdetour
  have hconn : (primal M.ends (kept.erase a)).Preconnected := by
    apply preconnected_of_replacements (preconnected_after_dualTree T)
    intro edge hedge p q hpq
    by_cases he : edge = a
    · subst edge
      exact reachable_of_unordered (hpq.symm.trans hend) hdetour
    · exact reachable_of_label (Finset.mem_erase.mpr ⟨he, hedge⟩) hpq
  have hb : M.boundaryEdges ⊆ kept.erase a := by
    intro k hk
    exact Finset.mem_erase.mpr ⟨fun he => haB (he ▸ hk), boundary_subset_after_dualTree T hk⟩
  have hc := preconnected_after_boundary M (kept.erase a) hconn hb
  have hsets : kept.erase a \ closingEdges M = (kept \ closingEdges M).erase a := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  rw [hsets] at hc
  exact not_preconnected_after_extra_erasure T hχ
    (Finset.mem_sdiff.mpr ⟨ha, fun h => haB (closingEdges_subset_boundary M h)⟩) hc

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityBridges
