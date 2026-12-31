/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Developing.Deck

@[expose] public section

namespace Bolza.ThetaFamily.Developing.CompactWindow

open scoped UpperHalfPlane
open Function Set Metric Topology
open ThetaFamily.Developing.Deck

/-- The compact base is covered by finitely many images of open native balls.
The union of the corresponding closed balls meets every fiber. -/
theorem exists_compact_window {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {pr : ℍ → X} (cov : IsCoveringMap pr) (hs : Surjective pr)
    (hf : ∀ z w, pr z = pr w ↔ ∃ g : positiveDeck pr, (g : ℍ ≃ᵢ ℍ) z = w) :
    ∃ K : Set ℍ, IsCompact K ∧ ∀ z, ∃ g : positiveDeck pr, ∃ u ∈ K,
      (g : ℍ ≃ᵢ ℍ) u = z := by
  let U : ℍ → Set X := fun z => pr '' ball z 1
  have hU : (univ : Set X) ⊆ ⋃ z, U z := by
    intro x _
    obtain ⟨z, rfl⟩ := hs x
    exact mem_iUnion.mpr ⟨z, ⟨z, mem_ball_self zero_lt_one, rfl⟩⟩
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover U
    (fun z => cov.isOpenMap _ isOpen_ball) hU
  let K := ⋃ j ∈ J, closedBall j 1
  refine ⟨K, J.isCompact_biUnion (fun j _ => isCompact_closedBall j 1), fun z => ?_⟩
  obtain ⟨j, hj, u, hu, he⟩ := mem_iUnion₂.mp (hJ (mem_univ (pr z)))
  obtain ⟨g, hg⟩ := (hf u z).mp he
  exact ⟨g, u, mem_iUnion₂.mpr ⟨j, hj, ball_subset_closedBall hu⟩, hg⟩

end Bolza.ThetaFamily.Developing.CompactWindow
