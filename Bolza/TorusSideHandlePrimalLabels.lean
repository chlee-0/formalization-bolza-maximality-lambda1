/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshPrimal
import Lean.Elab.Tactic.Omega

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusSideHandlePrimalLabels

open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshPrimal

variable {v e : ℕ} {ends : Fin e → Sym2 (Fin v)}

/-- A rooted connected set of vertices with the tree count on the actual
edge labels. Keeping labels preserves the chosen edges when endpoints coincide. -/
structure RootedLabels (ends : Fin e → Sym2 (Fin v)) (root : Fin v)
    (vertices : Finset (Fin v)) (edges : Finset (Fin e)) : Prop where
  root_mem : root ∈ vertices
  edge_ends : ∀ a ∈ edges, ∃ x ∈ vertices, ∃ y ∈ vertices, ends a = s(x, y)
  reachable : ∀ x ∈ vertices, (primal ends edges).Reachable root x
  card_eq : edges.card + 1 = vertices.card

private theorem RootedLabels.attach {root x y : Fin v} {vertices : Finset (Fin v)}
    {edges : Finset (Fin e)} (T : RootedLabels ends root vertices edges)
    (hx : x ∈ vertices) (hy : y ∉ vertices) {a : Fin e} (ha : ends a = s(x, y)) :
    RootedLabels ends root (insert y vertices) (insert a edges) := by
  have hfresh : a ∉ edges := by
    intro h
    obtain ⟨u, hu, w, hw, he⟩ := T.edge_ends a h
    rcases Sym2.eq_iff.mp (ha.symm.trans he) with ⟨_, hyw⟩ | ⟨_, hyu⟩
    · apply hy
      rwa [hyw]
    · apply hy
      rwa [hyu]
  have hle : primal ends edges ≤ primal ends (insert a edges) := by
    intro u w hadj
    obtain ⟨⟨b, hb, he⟩, hne⟩ := primal_adj.mp hadj
    exact primal_adj.mpr ⟨⟨b, Finset.mem_insert_of_mem hb, he⟩, hne⟩
  refine ⟨Finset.mem_insert_of_mem T.root_mem, ?_, ?_, ?_⟩
  · intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ⟨x, Finset.mem_insert_of_mem hx, y, Finset.mem_insert_self _ _, ha⟩
    · obtain ⟨u, hu, w, hw, he⟩ := T.edge_ends b hb
      exact ⟨u, Finset.mem_insert_of_mem hu, w, Finset.mem_insert_of_mem hw, he⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact (SimpleGraph.Reachable.mono hle (T.reachable x hx)).trans
        (reachable_of_label (Finset.mem_insert_self _ _) ha)
    · exact SimpleGraph.Reachable.mono hle (T.reachable z hz)
  · rw [Finset.card_insert_of_notMem hfresh, Finset.card_insert_of_notMem hy, T.card_eq]

private theorem exists_crossing {G : SimpleGraph (Fin v)} {S : Finset (Fin v)}
    {r z : Fin v} (hr : r ∈ S) (hz : z ∉ S) (hp : G.Reachable r z) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  classical
  by_contra h
  have hmem {y : Fin v} (walk : Relation.ReflTransGen G.Adj r y) : y ∈ S := by
    induction walk with
    | refl => exact hr
    | tail _ hedge ih =>
      by_contra hy
      exact h ⟨_, ih, _, hy, hedge⟩
  exact hz (hmem ((SimpleGraph.reachable_iff_reflTransGen r z).mp hp))

private theorem extend_to_all (kept : Finset (Fin e)) (hc : (primal ends kept).Connected)
    (n : ℕ) : ∀ {root : Fin v} {S : Finset (Fin v)} {B : Finset (Fin e)},
      RootedLabels ends root S B → B ⊆ kept → v - S.card = n →
      ∃ T ⊆ kept, B ⊆ T ∧ RootedLabels ends root Finset.univ T := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro root S B T hB hn
    by_cases hall : S = Finset.univ
    · subst S
      refine ⟨B, hB, ?_, T⟩
      intro a ha
      exact ha
    have hmissing : ∃ z : Fin v, z ∉ S := by
      by_contra h
      apply hall (Finset.eq_univ_of_forall ?_)
      intro z
      by_contra hz
      exact h ⟨z, hz⟩
    obtain ⟨z, hz⟩ := hmissing
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_crossing T.root_mem hz (hc.preconnected root z)
    obtain ⟨⟨a, ha, he⟩, _⟩ := primal_adj.mp hxy
    have hs : (insert y S).card ≤ v := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_le_card (Finset.subset_univ (insert y S))
    have hlt : v - (insert y S).card < n := by
      rw [Finset.card_insert_of_notMem hy] at hs ⊢
      omega
    have hnew : insert a B ⊆ kept := by
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ha
      · exact hB hb
    obtain ⟨D, hD, hcontains, htree⟩ := ih _ hlt (T.attach hx hy he) hnew rfl
    refine ⟨D, hD, ?_, htree⟩
    intro b hb
    exact hcontains (Finset.mem_insert_of_mem hb)

/-- Extend chosen rooted labels to a spanning set with the tree count
inside a connected allowed graph. No preselected edge is discarded. -/
theorem exists_spanning_labels (kept : Finset (Fin e)) (hc : (primal ends kept).Connected)
    {root : Fin v} {S : Finset (Fin v)} {B : Finset (Fin e)}
    (T : RootedLabels ends root S B) (hB : B ⊆ kept) :
    ∃ D ⊆ kept, B ⊆ D ∧ RootedLabels ends root Finset.univ D :=
  extend_to_all kept hc (v - S.card) T hB rfl

end Bolza.TorusSideHandlePrimalLabels
