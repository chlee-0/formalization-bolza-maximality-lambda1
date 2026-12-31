/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedTrialKleinCover

/-! Locally finite tiles with finitely many vertices leave isolated punctures. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.MarkedTrialVertexIsolation

open Filter Set Topology
open ThinPartFermi (Plane)
open NativeMarkedTrialTessellation (TileIndex)
open NativeMarkedTrialKleinCover (kleinTile kleinTiles_finite_near)
open NativeKleinPatch (disk disk_open)

theorem exists_ball_avoiding_other_vertices
    (vertices : TileIndex → Set Plane)
    (hfinite : ∀ i, (vertices i).Finite)
    (hsub : ∀ i, vertices i ⊆ kleinTile i) {p : Plane} (hp : p ∈ disk) :
    ∃ r > 0, Metric.ball p r ⊆ disk ∧
      ∀ q ∈ Metric.ball p r, q ≠ p → ∀ i, q ∉ vertices i := by
  obtain ⟨S, hS, hfin⟩ := kleinTiles_finite_near hp
  let K : Set TileIndex := {i | (kleinTile i ∩ S).Nonempty}
  let W : Set Plane := ⋃ i ∈ K, vertices i
  have hW : W.Finite := hfin.biUnion (fun i _ => hfinite i)
  have hclosed : IsClosed (W \ {p}) := (hW.subset sdiff_subset).isClosed
  have hnot : p ∈ (W \ {p})ᶜ := by simp
  have hNear : disk ∩ (S ∩ (W \ {p})ᶜ) ∈ 𝓝 p :=
    Filter.inter_mem (disk_open.mem_nhds hp)
      (Filter.inter_mem hS (hclosed.isOpen_compl.mem_nhds hnot))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hNear
  refine ⟨r, hr, fun q hq => (hball hq).1, ?_⟩
  intro q hq hne i hvertex
  have hi : i ∈ K := ⟨q, hsub i hvertex, (hball hq).2.1⟩
  have hw : q ∈ W := mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hvertex⟩⟩
  exact (hball hq).2.2 ⟨hw, hne⟩

end Bolza.KYBall.MarkedTrialVertexIsolation

#print axioms Bolza.KYBall.MarkedTrialVertexIsolation.exists_ball_avoiding_other_vertices
