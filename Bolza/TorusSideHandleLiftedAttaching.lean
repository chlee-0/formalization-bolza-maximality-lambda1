/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleSlotDevelopment
public import Bolza.PaperSkeleton.ClosedGeodesicsLoops
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleLiftedAttaching

open Set Topology Convexity
open PaperSkeleton.Model PaperSkeleton.ClosedGeodesicsLoops
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open ThinPartEmbeddedCollar (ambientProjection ambientProjection_eq_iff)
open TorusSideHandleFaceRamps TorusSideHandleSlotDevelopment
open scoped UpperHalfPlane

/-- Two lifts of the same parametrized edge agree after a single deck
translation, including when the attaching map reverses the endpoints. -/
theorem exists_deck_align_edge_lifts (X : Surface) (E : EdgeDomain ≃ₜ EdgeDomain)
    (A B : C(EdgeDomain, ℍ)) (hproj : ∀ s, X.projection (A s) = X.projection (B (E s))) :
    ∃ g : X.group, ∀ s, (g : ℍ ≃ᵢ ℍ) (A s) = B (E s) := by
  letI edgeConnected : ConnectedSpace EdgeDomain :=
    edgeInterval.symm.surjective.connectedSpace edgeInterval.symm.continuous
  let s₀ : EdgeDomain := StdSimplex.single 0
  have h₀ : ambientProjection X.group (A s₀) = ambientProjection X.group (B (E s₀)) := by
    apply X.quotient.injective
    simpa only [X.projection_eq] using hproj s₀
  obtain ⟨g, hg⟩ := (ambientProjection_eq_iff X.group _ _).mp h₀
  have h : (fun s => (g : ℍ ≃ᵢ ℍ) (A s)) = fun s => B (E s) := by
    refine (projection_covering X).eq_of_comp_eq ((g : ℍ ≃ᵢ ℍ).continuous.comp A.continuous)
      (B.continuous.comp E.continuous) ?_ s₀ hg
    funext s
    exact (projection_invariant X g (A s)).trans (hproj s)
  exact ⟨g, congrFun h⟩

private theorem single_one_ne_zero : (StdSimplex.single (1 : Fin 2) : EdgeDomain) ≠ StdSimplex.single 0 := by
  intro h
  have he := congrArg edgeInterval h
  rw [edgeInterval_single_one, edgeInterval_single_zero] at he
  exact (one_ne_zero : (1 : ℝ) ≠ 0) (congrArg Subtype.val he)

/-- The lifted attaching identity produces the endpoint alignment in
the developed slot data. The same motion aligns both endpoints. -/
theorem exists_slot_development_of_edge_lifts (X : Surface) (E : EdgeDomain ≃ₜ EdgeDomain)
    (V : Fin 3 → ℍ) (i : Fin 3) (A B : C(EdgeDomain, ℍ))
    (hvertex : ∀ j : Fin 2, A (StdSimplex.single j) = V (sideCorner i j))
    (hproj : ∀ s, X.projection (A s) = X.projection (B (E s))) :
    Nonempty (SlotDevelopment X E V i (B (StdSimplex.single 0)) (B (StdSimplex.single 1))) := by
  obtain ⟨g, hg⟩ := exists_deck_align_edge_lifts X E A B hproj
  refine ⟨⟨g, ?_⟩⟩
  intro j
  rw [← hvertex j, hg]
  obtain ⟨k, hk⟩ := edge_homeomorph_vertex E j
  fin_cases k
  · simp [endpointNumber, hk]
  · simp [endpointNumber, hk, single_one_ne_zero]

end Bolza.TorusSideHandleLiftedAttaching
