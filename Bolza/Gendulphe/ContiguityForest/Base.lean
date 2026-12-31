/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace Bolza.Gendulphe.ContiguityForest.Base

def NoIsolated {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ v, ∃ w, G.Adj v w

instance noIsolatedDecidable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Decidable (NoIsolated G) := by
  unfold NoIsolated
  infer_instance

/-- An edge list for a labelled simple graph. Each undirected edge is listed once. -/
abbrev Pattern := List (ℕ × ℕ)

def graph (n : ℕ) (edges : Pattern) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ edges.any (fun e =>
    (i.val == e.1 && j.val == e.2) || (j.val == e.1 && i.val == e.2)) = true
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa only [Bool.or_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance graphAdjDecidable (n : ℕ) (edges : Pattern) :
    DecidableRel (graph n edges).Adj := fun _ _ => by
  unfold graph
  dsimp only
  infer_instance

/-- The lists through size five include isolated vertices. At size six only the
ten patterns with no isolated vertices are needed. -/
def patterns : ℕ → List Pattern
  | 0 => [[]]
  | 1 => [[]]
  | 2 => [[], [(0, 1)]]
  | 3 => [[], [(0, 1)], [(0, 1), (1, 2)]]
  | 4 => [[], [(0, 1)], [(0, 1), (1, 2)], [(0, 1), (2, 3)],
      [(0, 1), (1, 2), (2, 3)], [(0, 1), (0, 2), (0, 3)]]
  | 5 => [[], [(0, 1)], [(0, 1), (1, 2)], [(0, 1), (2, 3)],
      [(0, 1), (1, 2), (2, 3)], [(0, 1), (0, 2), (0, 3)],
      [(0, 1), (1, 2), (3, 4)], [(0, 1), (1, 2), (2, 3), (3, 4)],
      [(0, 1), (0, 2), (0, 3), (0, 4)], [(0, 1), (0, 2), (0, 3), (3, 4)]]
  | 6 => [
      [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)], -- path
      [(0, 1), (0, 2), (2, 3), (0, 4), (4, 5)], -- branches of lengths 1, 2, 2
      [(0, 1), (0, 2), (0, 3), (0, 4), (4, 5)], -- degree-four tree
      [(0, 1), (0, 2), (0, 3), (3, 4), (3, 5)], -- double star
      [(0, 1), (0, 2), (0, 3), (3, 4), (4, 5)], -- branches of lengths 1, 1, 3
      [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5)], -- five-leaf star
      [(0, 1), (1, 2), (2, 3), (4, 5)], -- four-vertex path and an edge
      [(0, 1), (0, 2), (0, 3), (4, 5)], -- three-leaf star and an edge
      [(0, 1), (1, 2), (3, 4), (4, 5)], -- two three-vertex paths
      [(0, 1), (2, 3), (4, 5)]] -- three edges
  | _ => []

def patternEdges (n : ℕ) (i : Fin (patterns n).length) : Pattern :=
  ((patterns n)[i.val]?).getD []

abbrev patternGraph (n : ℕ) (i : Fin (patterns n).length) : SimpleGraph (Fin n) :=
  graph n (patternEdges n i)

def attachAdj (n : ℕ) (edges : Pattern) (p : Option (Fin n)) (i j : Fin (n + 1)) : Bool :=
  match finSuccEquiv n i, finSuccEquiv n j with
  | none, none => false
  | none, some j => p == some j
  | some i, none => p == some i
  | some i, some j => decide ((graph n edges).Adj i j)

/-- Add vertex zero, either isolated or with a single neighbor in the old graph. -/
def attach (n : ℕ) (edges : Pattern) (p : Option (Fin n)) : SimpleGraph (Fin (n + 1)) where
  Adj i j := attachAdj n edges p i j = true
  symm := ⟨by
    intro i j
    cases hi : finSuccEquiv n i <;> cases hj : finSuccEquiv n j <;>
      simp [attachAdj, hi, hj, SimpleGraph.adj_comm]⟩
  loopless := ⟨by
    intro i
    cases hi : finSuccEquiv n i <;> simp [attachAdj, hi]⟩

instance attachAdjDecidable (n : ℕ) (edges : Pattern) (p : Option (Fin n)) :
    DecidableRel (attach n edges p).Adj := fun i j =>
  inferInstanceAs (Decidable (attachAdj n edges p i j = true))

@[simp] theorem attach_zero_zero (n : ℕ) (edges : Pattern) (p : Option (Fin n)) :
    ¬ (attach n edges p).Adj 0 0 := (attach n edges p).loopless.irrefl 0

@[simp] theorem attach_zero_succ (n : ℕ) (edges : Pattern) (p : Option (Fin n)) (j : Fin n) :
    (attach n edges p).Adj 0 j.succ ↔ p = some j := by
  simp [attach, attachAdj]

@[simp] theorem attach_succ_zero (n : ℕ) (edges : Pattern) (p : Option (Fin n)) (i : Fin n) :
    (attach n edges p).Adj i.succ 0 ↔ p = some i := by
  simp [attach, attachAdj]

@[simp] theorem attach_succ_succ (n : ℕ) (edges : Pattern) (p : Option (Fin n)) (i j : Fin n) :
    (attach n edges p).Adj i.succ j.succ ↔ (graph n edges).Adj i j := by
  simp [attach, attachAdj]

/-- A table entry gives the new pattern index and the relabeling from that
pattern to the graph obtained by adding the vertex. -/
abbrev Transition := ℕ × List ℕ

def entry (table : List (List Transition)) (i j : ℕ) : Transition :=
  ((table[i]?).getD [])[j]?.getD (0, [])

def permutation (n : ℕ) (t : Transition) (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨(t.2[i.val]?.getD 0) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

def ValidTable (n : ℕ) (onlyNoIsolated : Bool) (table : List (List Transition)) : Prop :=
  ∀ (i : Fin (patterns n).length) (j : Fin (n + 1)),
    let G := attach n (patternEdges n i) (finSuccEquiv n j)
    let t := entry table i.val j.val
    let f := permutation n t
    (onlyNoIsolated = true → NoIsolated G) →
      t.1 < (patterns (n + 1)).length ∧
      (∀ a b, f a = f b → a = b) ∧
      (∀ a b, G.Adj (f a) (f b) ↔
        (graph (n + 1) (((patterns (n + 1))[t.1]?).getD [])).Adj a b)

theorem table_step {n : ℕ} {flag : Bool} {table : List (List Transition)}
    (ok : ValidTable n flag table) (i : Fin (patterns n).length) (p : Option (Fin n))
    (h : flag = true → NoIsolated (attach n (patternEdges n i) p)) :
    ∃ k : Fin (patterns (n + 1)).length,
      Nonempty (patternGraph (n + 1) k ≃g attach n (patternEdges n i) p) := by
  let j := (finSuccEquiv n).symm p
  have hj : finSuccEquiv n j = p := (finSuccEquiv n).apply_symm_apply p
  have h'' : flag = true → NoIsolated (attach n (patternEdges n i) (finSuccEquiv n j)) := by
    rw [hj]
    exact h
  have h' := ok i j h''
  let t := entry table i.val j.val
  obtain ⟨hk, hinj, hadj⟩ := h'
  have hf : Function.Injective (permutation n t) := fun _ _ hab => hinj _ _ hab
  let e := Equiv.ofBijective (permutation n t) (Finite.injective_iff_bijective.mp hf)
  refine ⟨⟨t.1, hk⟩, ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩⟩
  intro a b
  change (attach n (patternEdges n i) p).Adj (permutation n t a) (permutation n t b) ↔
    (graph (n + 1) (((patterns (n + 1))[t.1]?).getD [])).Adj a b
  simpa only [hj] using hadj a b

theorem noIsolated_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : NoIsolated H) : NoIsolated G := by
  intro v
  obtain ⟨w, hw⟩ := h (e v)
  exact ⟨e.symm w, e.map_adj_iff.mp (by simpa only [RelIso.apply_symm_apply] using hw)⟩

end Bolza.Gendulphe.ContiguityForest.Base
