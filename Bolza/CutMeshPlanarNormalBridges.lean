/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsForest

@[expose] public section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalBridges

open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshPrimal
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshEqualityCount
open PaperSkeleton.BersDraft.CutMeshEqualityBridges PaperSkeleton.BersDraft.CutMeshEqualityPantsForest

variable {v e f b : ℕ} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

/-- Deleting a retained forest label separates its endpoints even with all
the cuff labels present. Every other retained label stays on one side. -/
theorem bridge_sides (D : DualTree M Finset.univ removed)
    (hχ : (v : ℤ) - (e : ℤ) + (f : ℤ) + (b : ℤ) = 2)
    {a : Fin e} (ha : a ∈ forestEdges M removed) {u w : Fin v}
    (hend : M.ends a = s(u, w)) :
    ∃ side : Fin v → Prop, side u ∧ ¬ side w ∧
      ∀ d ∈ (Finset.univ \ removed).erase a, ∀ x y,
        M.ends d = s(x, y) → (side x ↔ side y) := by
  let G := primal M.ends ((Finset.univ \ removed).erase a)
  refine ⟨G.Reachable u, SimpleGraph.Reachable.refl u, ?_, ?_⟩
  · exact nonboundary_edge_no_detour D hχ (mem_forestEdges.mp ha).1
      (mem_forestEdges.mp ha).2 hend
  · intro d hd x y hxy
    have h : G.Reachable x y := reachable_of_label hd hxy
    exact ⟨fun hx => hx.trans h, fun hy => hy.trans h.symm⟩

/-- The choice of side at a single cuff vertex determines the side of the
entire labelled cuff, also for loops and parallel edges. -/
theorem cuff_side_constant {a : Fin e} (D : DualTree M Finset.univ removed)
    (ha : a ∈ forestEdges M removed) (side : Fin v → Prop)
    (hs : ∀ d ∈ (Finset.univ \ removed).erase a, ∀ x y,
      M.ends d = s(x, y) → (side x ↔ side y))
    (i : Fin b) (j : Fin ((M.cycle i).length + 1)) :
    side ((M.cycle i).vertex 0) ↔ side ((M.cycle i).vertex j) := by
  induction j using Fin.induction with
  | zero => exact Iff.rfl
  | succ j ih =>
      have hb : (M.cycle i).edge j.castSucc ∈ M.boundaryEdges :=
        (M.boundaryCover _).mpr ⟨i, j.castSucc, rfl⟩
      have hne : (M.cycle i).edge j.castSucc ≠ a :=
        fun he => (mem_forestEdges.mp ha).2 (he ▸ hb)
      exact ih.trans (hs _ (Finset.mem_erase.mpr ⟨hne, boundary_subset_after_dualTree D hb⟩)
        _ _ ((M.cycle i).along j))

end Bolza.CutMeshPlanarNormalBridges
