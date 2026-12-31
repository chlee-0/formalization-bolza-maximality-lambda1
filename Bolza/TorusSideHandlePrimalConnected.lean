/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshPrimal
public import Bolza.TorusSideHandleClosedIncidence
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandlePrimalConnected

open Set Topology
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshPrimal
open PaperSkeleton.BersDraft.CutMeshCellRealization
open TorusSideHandleClosedLabels TorusSideHandleClosedIncidence

variable {v e f : ℕ}

private theorem face_corner_reachable (endpoints : Fin e → Sym2 (Fin v)) (C : Fin f → Fin 3 → Fin v)
    (E : Fin f → Fin 3 → Fin e)
    (hjoins : ∀ q i, endpoints (E q i) = s(C q i, C q (i + 1))) (q : Fin f) (i : Fin 3) :
    (primal endpoints Finset.univ).Reachable (C q 0) (C q i) := by
  have h (j : Fin 3) : (primal endpoints Finset.univ).Reachable (C q j) (C q (j + 1)) :=
    reachable_of_label (Finset.mem_univ (E q j)) (hjoins q j)
  fin_cases i
  · exact SimpleGraph.Reachable.refl _
  · exact h 0
  · exact (h 0).trans (h 1)

private theorem face_corner_reachable_of_adj (endpoints : Fin e → Sym2 (Fin v))
    (C : Fin f → Fin 3 → Fin v) (E : Fin f → Fin 3 → Fin e)
    (hj : ∀ q i, endpoints (E q i) = s(C q i, C q (i + 1)))
    {q r : Fin f} (h : (dual E).Adj q r) :
    (primal endpoints Finset.univ).Reachable (C q 0) (C r 0) := by
  obtain ⟨_, i, j, he⟩ := h
  have hp := (hj q i).symm.trans ((congrArg endpoints he).trans (hj r j))
  have hc := face_corner_reachable endpoints C E hj
  rcases Sym2.eq_iff.mp hp with ⟨h₁, _⟩ | ⟨h₁, _⟩
  · exact (hc q i).trans (h₁.symm ▸ (hc r j).symm)
  · exact (hc q i).trans (h₁.symm ▸ (hc r (j + 1)).symm)

private theorem face_corner_reachable_of_walk (endpoints : Fin e → Sym2 (Fin v))
    (C : Fin f → Fin 3 → Fin v) (E : Fin f → Fin 3 → Fin e)
    (hj : ∀ q i, endpoints (E q i) = s(C q i, C q (i + 1)))
    {q r : Fin f} (w : (dual E).Walk q r) :
    (primal endpoints Finset.univ).Reachable (C q 0) (C r 0) := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h _ ih => exact (face_corner_reachable_of_adj endpoints C E hj h).trans ih

/-- Walking across faces along shared edges connects every vertex
in the primal graph when the corners exhaust the vertex labels. -/
theorem primal_connected_of_dual (endpoints : Fin e → Sym2 (Fin v)) (C : Fin f → Fin 3 → Fin v)
    (E : Fin f → Fin 3 → Fin e)
    (hj : ∀ q i, endpoints (E q i) = s(C q i, C q (i + 1)))
    (hcorner : ∀ a, ∃ q i, C q i = a) (hd : (dual E).Connected) :
    (primal endpoints Finset.univ).Connected := by
  obtain ⟨root⟩ := hd.nonempty
  suffices hroot : ∀ a, (primal endpoints Finset.univ).Reachable (C root 0) a from
    { preconnected := fun a b => (hroot a).symm.trans (hroot b)
      nonempty := ⟨C root 0⟩ }
  intro a
  obtain ⟨q, i, rfl⟩ := hcorner a
  obtain ⟨w⟩ := hd.preconnected root q
  exact (face_corner_reachable_of_walk endpoints C E hj w).trans (face_corner_reachable endpoints C E hj q i)

theorem labelled_primal_connected {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (G : Fin f → C(FaceDomain, Y)) (hG : ∀ q, Function.Injective (G q))
    (hd : (dual (faceEdge G)).Connected) : (primal (ends G) Finset.univ).Connected := by
  apply primal_connected_of_dual _ (corner G) (faceEdge G) (faceJoins G hG) _ hd
  intro a
  let x := (vertexNumber G).symm a
  obtain ⟨⟨q, i⟩, he⟩ := x.property
  exact ⟨q, i, vertexPoint_injective G ((vertexPoint_corner G q i).trans he)⟩

end Bolza.TorusSideHandlePrimalConnected
