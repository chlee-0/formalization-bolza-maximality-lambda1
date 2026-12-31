/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBridges
import all Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalBridgeColors

open Set CutMeshPlanarNormalBridges
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshPrimal
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshDualDeletion
open PaperSkeleton.BersDraft.CutMeshEqualityBridges PaperSkeleton.BersDraft.CutMeshEqualityCount
open PaperSkeleton.BersDraft.CutMeshEqualityPantsForest

variable {v e f b : ℕ} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

/-- Color a vertex by reachability from the initial vertex after deleting
the specified forest label. -/
def bridgeColor (M : SurfaceMesh v e f b) (removed : Finset (Fin e))
    (a : Fin e) (u x : Fin v) : Prop :=
  (primal M.ends ((Finset.univ \ removed).erase a)).Reachable u x

theorem bridgeColor_along_label {a d : Fin e} {u x y : Fin v}
    (hd : d ∈ (Finset.univ \ removed).erase a) (he : M.ends d = s(x, y)) :
    bridgeColor M removed a u x ↔ bridgeColor M removed a u y := by
  have h : (primal M.ends ((Finset.univ \ removed).erase a)).Reachable x y := reachable_of_label hd he
  exact ⟨fun hx => hx.trans h, fun hy => hy.trans h.symm⟩

private theorem trail_avoids_bridge (D : DualTree M Finset.univ removed)
    (hχ : (v : ℤ) - (e : ℤ) + (f : ℤ) + (b : ℤ) = 2)
    {a : Fin e} (ha : a ∈ forestEdges M removed) {u w x y : Fin v}
    (hend : M.ends a = s(u, w))
    {p : (primal M.ends (Finset.univ \ removed)).Walk x y} (hp : p.IsTrail)
    (hcolor : bridgeColor M removed a u x ↔ bridgeColor M removed a u y) :
    M.ends a ∉ p.edges := by
  let G := primal M.ends (Finset.univ \ removed)
  let H := primal M.ends ((Finset.univ \ removed).erase a)
  have hcut : ¬ H.Reachable u w :=
    nonboundary_edge_no_detour D hχ (mem_forestEdges.mp ha).1 (mem_forestEdges.mp ha).2 hend
  have hdel : G.deleteEdges {s(u, w)} ≤ H := kept_erasure_le (fun _ h => h) hend
  rw [hend]
  by_cases hx : bridgeColor M removed a u x
  · have hy := hcolor.mp hx
    have hx' : ¬ (G.deleteEdges {s(u, w)}).Reachable x w :=
      fun h => hcut (hx.trans (SimpleGraph.Reachable.mono hdel h))
    have hy' : ¬ (G.deleteEdges {s(u, w)}).Reachable y w :=
      fun h => hcut (hy.trans (SimpleGraph.Reachable.mono hdel h))
    exact hp.notMem_edges_of_not_reachable hx' hy'
  · have hy : ¬ bridgeColor M removed a u y := fun h => hx (hcolor.mpr h)
    have hswap : s(u, w) = s(w, u) := Sym2.eq_swap
    have hdel' : G.deleteEdges {s(w, u)} ≤ H := by rwa [← hswap]
    have hx' : ¬ (G.deleteEdges {s(w, u)}).Reachable x u :=
      fun h => hx (SimpleGraph.Reachable.mono hdel' h).symm
    have hy' : ¬ (G.deleteEdges {s(w, u)}).Reachable y u :=
      fun h => hy (SimpleGraph.Reachable.mono hdel' h).symm
    rw [hswap]
    exact hp.notMem_edges_of_not_reachable hx' hy'

private theorem boundary_walk_of_avoids_forest {x y : Fin v}
    (p : (primal M.ends (Finset.univ \ removed)).Walk x y)
    (hp : ∀ a ∈ forestEdges M removed, M.ends a ∉ p.edges) :
    (primal M.ends M.boundaryEdges).Reachable x y := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h p ih =>
    obtain ⟨⟨d, hd, he⟩, _⟩ := primal_adj.mp h
    have hb : d ∈ M.boundaryEdges := by
      by_contra hdB
      apply hp d (mem_forestEdges.mpr ⟨hd, hdB⟩)
      rw [SimpleGraph.Walk.edges_cons]
      exact List.mem_cons.mpr (Or.inl he)
    exact (reachable_of_label hb he).trans (ih fun a ha hm =>
      hp a ha (by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons.mpr (Or.inr hm)))

/-- Agreement in every bridge cut is precisely reachability by cuff
edges. The reverse implication uses a simple path and the bridge test
on each of its edges. -/
theorem same_bridge_colors_iff_boundary_reachable (D : DualTree M Finset.univ removed)
    (hχ : (v : ℤ) - (e : ℤ) + (f : ℤ) + (b : ℤ) = 2)
    (endsAt : Fin e → Fin 2 → Fin v) (he : ∀ a, M.ends a = s(endsAt a 0, endsAt a 1))
    (x y : Fin v) :
    (∀ a ∈ forestEdges M removed,
      bridgeColor M removed a (endsAt a 0) x ↔ bridgeColor M removed a (endsAt a 0) y) ↔
      (primal M.ends M.boundaryEdges).Reachable x y := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := (preconnected_after_dualTree D x y).exists_isPath
    exact boundary_walk_of_avoids_forest p fun a ha =>
      trail_avoids_bridge D hχ ha (he a) hp.isTrail (h a ha)
  · intro h a ha
    have hmono : primal M.ends M.boundaryEdges ≤ primal M.ends ((Finset.univ \ removed).erase a) := by
      intro z w hw
      obtain ⟨⟨d, hd, hdend⟩, hn⟩ := primal_adj.mp hw
      have hda : d ≠ a := fun h => (mem_forestEdges.mp ha).2 (h ▸ hd)
      exact primal_adj.mpr ⟨⟨d, Finset.mem_erase.mpr ⟨hda, boundary_subset_after_dualTree D hd⟩, hdend⟩, hn⟩
    have hxy := SimpleGraph.Reachable.mono hmono h
    exact ⟨fun hx => hx.trans hxy, fun hy => hy.trans hxy.symm⟩

end Bolza.CutMeshPlanarNormalBridgeColors
