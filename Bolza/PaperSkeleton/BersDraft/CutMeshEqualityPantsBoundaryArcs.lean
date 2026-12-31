/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Path
import all Bolza.ThetaFamily.DoubleAtlasClosedSewing

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsBoundaryArcs

open Set Function Topology

/-- A marked arc and its complementary closed arc, both parametrized
from the first endpoint to the second. -/
structure BoundaryArcs (X : Type) [TopologicalSpace X] where
  start : X
  finish : X
  marked : Path start finish
  rest : Path start finish
  marked_injective : Injective marked
  rest_injective : Injective rest
  cover : range marked ∪ range rest = univ
  meet : range marked ∩ range rest = {start, finish}

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private theorem arc_cross (A : BoundaryArcs X) (u v : unitInterval) :
    A.marked u = A.rest v ↔ (u = 0 ∧ v = 0) ∨ (u = 1 ∧ v = 1) := by
  constructor
  · intro h
    have hm : A.marked u ∈ range A.marked ∩ range A.rest :=
      ⟨mem_range_self u, ⟨v, h.symm⟩⟩
    rw [A.meet, mem_insert_iff, mem_singleton_iff] at hm
    rcases hm with hs | hf
    · exact Or.inl ⟨A.marked_injective (hs.trans A.marked.source.symm),
        A.rest_injective (h.symm.trans (hs.trans A.rest.source.symm))⟩
    · exact Or.inr ⟨A.marked_injective (hf.trans A.marked.target.symm),
        A.rest_injective (h.symm.trans (hf.trans A.rest.target.symm))⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact A.marked.source.trans A.rest.source.symm
    · exact A.marked.target.trans A.rest.target.symm

private theorem boundary_quotient [T2Space X] (A : BoundaryArcs X) :
    IsQuotientMap (Sum.elim A.marked A.rest : unitInterval ⊕ unitInterval → X) := by
  refine IsQuotientMap.of_surjective_continuous ?_ (A.marked.continuous.sumElim A.rest.continuous)
  intro x
  have hx : x ∈ range A.marked ∪ range A.rest := by rw [A.cover]; exact mem_univ _
  rcases hx with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · exact ⟨Sum.inl u, rfl⟩
  · exact ⟨Sum.inr u, rfl⟩

/-- Match both arcs with their parameters, so that the identification
on the common endpoint set is the same in the two charts. -/
theorem exists_boundary_match [T2Space X] [T2Space Y] (A : BoundaryArcs X) (B : BoundaryArcs Y) :
    ∃ E : X ≃ₜ Y, (∀ t, E (A.marked t) = B.marked t) ∧ ∀ t, E (A.rest t) = B.rest t := by
  have hker : ∀ u v : unitInterval ⊕ unitInterval,
      Sum.elim A.marked A.rest u = Sum.elim A.marked A.rest v ↔
        Sum.elim B.marked B.rest u = Sum.elim B.marked B.rest v := by
    rintro (u | u) (v | v)
    · exact A.marked_injective.eq_iff.trans B.marked_injective.eq_iff.symm
    · exact (arc_cross A u v).trans (arc_cross B u v).symm
    · exact eq_comm.trans ((arc_cross A v u).trans ((arc_cross B v u).symm.trans eq_comm))
    · exact A.rest_injective.eq_iff.trans B.rest_injective.eq_iff.symm
  obtain ⟨E, hE⟩ := ThetaFamily.DoubleAtlasClosedSewing.compare_maps
    (boundary_quotient A) (boundary_quotient B) hker
  exact ⟨E, fun t => hE (Sum.inl t), fun t => hE (Sum.inr t)⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsBoundaryArcs
