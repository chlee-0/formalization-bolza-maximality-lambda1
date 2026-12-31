/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshBase

/-- Connectivity forgets multiplicity and loops. Counts still use edge labels. -/
noncomputable def primal {v e : ℕ} (ends : Fin e → Sym2 (Fin v))
    (kept : Finset (Fin e)) : SimpleGraph (Fin v) := by
  classical
  exact SimpleGraph.fromEdgeSet (↑(kept.image ends) : Set (Sym2 (Fin v)))

/-- The dual support on faces. Its edges can be lifted to pairs of slots with
the same edge label. -/
def dual {e f : ℕ} (faceEdge : Fin f → Fin 3 → Fin e) : SimpleGraph (Fin f) where
  Adj p q := p ≠ q ∧ ∃ i j, faceEdge p i = faceEdge q j
  symm.symm := by
    intro p q h
    obtain ⟨hne, i, j, hij⟩ := h
    exact ⟨hne.symm, j, i, hij.symm⟩
  loopless.irrefl := fun _ h => h.1 rfl

/-- All occurrences of an edge label, including repeated slots of one face. -/
def edgeSlots {e f : ℕ} (faceEdge : Fin f → Fin 3 → Fin e) (a : Fin e) :
    Finset (Fin f × Fin 3) :=
  Finset.univ.filter (fun q => faceEdge q.1 q.2 = a)

@[simp] theorem mem_edgeSlots {e f : ℕ} (faceEdge : Fin f → Fin 3 → Fin e)
    (a : Fin e) (p : Fin f × Fin 3) :
    p ∈ edgeSlots faceEdge a ↔ faceEdge p.1 p.2 = a := by
  simp [edgeSlots]

/-- A boundary circle as a labelled path and its closing edge. A path of
length zero gives a loop and a path of length one gives a two-edge circle. -/
structure BoundaryCycle {v e : ℕ} (ends : Fin e → Sym2 (Fin v)) where
  length : ℕ
  vertex : Fin (length + 1) → Fin v
  edge : Fin (length + 1) → Fin e
  vertex_injective : Function.Injective vertex
  edge_injective : Function.Injective edge
  along : ∀ i : Fin length, ends (edge i.castSucc) = s(vertex i.castSucc, vertex i.succ)
  close : ends (edge (Fin.last length)) = s(vertex (Fin.last length), vertex 0)

/-- A connected triangular mesh with its labelled boundary cycles. -/
structure SurfaceMesh (v e f b : ℕ) where
  ends : Fin e → Sym2 (Fin v)
  corner : Fin f → Fin 3 → Fin v
  faceEdge : Fin f → Fin 3 → Fin e
  faceJoins : ∀ q i, ends (faceEdge q i) = s(corner q i, corner q (i + 1))
  boundaryEdges : Finset (Fin e)
  slotCount : ∀ a, (edgeSlots faceEdge a).card = if a ∈ boundaryEdges then 1 else 2
  cycle : Fin b → BoundaryCycle ends
  cycleVertices : Pairwise (fun i j =>
    Disjoint (Set.range (cycle i).vertex) (Set.range (cycle j).vertex))
  cycleEdges : Pairwise (fun i j =>
    Disjoint (Set.range (cycle i).edge) (Set.range (cycle j).edge))
  boundaryCover : ∀ a, a ∈ boundaryEdges ↔ ∃ i j, (cycle i).edge j = a
  primalConnected : (primal ends Finset.univ).Connected
  dualConnected : (dual faceEdge).Connected

end Bolza.PaperSkeleton.BersDraft.CutMeshBase
