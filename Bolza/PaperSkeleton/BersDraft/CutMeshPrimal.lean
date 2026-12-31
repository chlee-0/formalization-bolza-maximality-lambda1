/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshBase
import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshPrimal

open CutMeshBase

variable {v e : ℕ} {ends : Fin e → Sym2 (Fin v)}

theorem primal_adj {kept : Finset (Fin e)} {x y : Fin v} :
    (primal ends kept).Adj x y ↔ (∃ a ∈ kept, ends a = s(x, y)) ∧ x ≠ y := by
  classical
  simp [primal, Finset.mem_image]

/-- A retained label joins its endpoints even when those endpoints coincide. -/
theorem reachable_of_label {kept : Finset (Fin e)} {a : Fin e}
    {x y : Fin v} (ha : a ∈ kept) (hxy : ends a = s(x, y)) :
    (primal ends kept).Reachable x y := by
  by_cases h : x = y
  · subst y
    exact SimpleGraph.Reachable.refl x
  · exact (primal_adj.mpr ⟨⟨a, ha, hxy⟩, h⟩).reachable

theorem reachable_of_unordered {G : SimpleGraph (Fin v)} {x y u w : Fin v}
    (h : s(x, y) = s(u, w)) (hp : G.Reachable u w) : G.Reachable x y := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hp
  · exact hp.symm

/-- Replace each step of an old walk by a walk in the retained graph. -/
theorem preconnected_of_replacements {kept next : Finset (Fin e)}
    (hc : (primal ends kept).Preconnected)
    (replace : ∀ a ∈ kept, ∀ x y, ends a = s(x, y) → (primal ends next).Reachable x y) :
    (primal ends next).Preconnected := by
  intro u w
  refine (hc u w).elim fun p => ?_
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h _ ih =>
    obtain ⟨⟨a, ha, he⟩, _⟩ := primal_adj.mp h
    exact (replace a ha _ _ he).trans ih

/-- Each simple support edge has a label in the retained finset. -/
theorem card_vertices_le_card_labels_add_one (kept : Finset (Fin e))
    (hc : (primal ends kept).Connected) : v ≤ kept.card + 1 := by
  classical
  let G := primal ends kept
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  have hs : G.edgeFinset ⊆ kept.image ends := by
    intro edge h
    have hm : edge ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp h
    change edge ∈ (SimpleGraph.fromEdgeSet (↑(kept.image ends) : Set (Sym2 (Fin v)))).edgeSet at hm
    rw [SimpleGraph.edgeSet_fromEdgeSet] at hm
    exact hm.1
  have hcount : Nat.card (Fin v) ≤ Nat.card G.edgeSet + 1 :=
    hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
    ← SimpleGraph.edgeFinset_card] at hcount
  exact hcount.trans (Nat.add_le_add_right
    ((Finset.card_le_card hs).trans Finset.card_image_le) 1)

end Bolza.PaperSkeleton.BersDraft.CutMeshPrimal
