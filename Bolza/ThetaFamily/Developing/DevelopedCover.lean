/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Developing.Projection
public import Bolza.ThetaFamily.Developing.CompactWindow

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.Developing.DevelopedCover

open scoped UpperHalfPlane MatrixGroups
open Filter Set Topology
open ThetaFamily.MobiusAtlas
open ThetaFamily.Developing.Germs
open ThetaFamily.Developing.GermCover
open ThetaFamily.Developing.Projection
open ThetaFamily.Developing.Deck
open ThetaFamily.Developing.CompactWindow
open ThinPartUniformizingAction (nativeSL2)
open ThinPartAmbientCharts (LocalDisjoint)

universe u v

/-- The developed hyperbolic cover, its effective positive group, and a
compact subset meeting every orbit. -/
structure DevelopedCover (X : Type u) [TopologicalSpace X] (A : MobiusAtlas.{u, v} X) where
  pr : ℍ → X
  G : Subgroup (ℍ ≃ᵢ ℍ)
  covering : IsCoveringMap pr
  surjective : Function.Surjective pr
  local_mobius : ∀ z, ∃ i, pr z ∈ A.dom i ∧ ∃ a : SL(2, ℝ),
    ∀ᶠ w in 𝓝 z, A.chart i (pr w) = nativeSL2 a w
  fiber_eq : ∀ z w, pr z = pr w ↔ ∃ g : G, (g : ℍ ≃ᵢ ℍ) z = w
  positive : ∀ g : G, ∃ a : SL(2, ℝ), nativeSL2 a = (g : ℍ ≃ᵢ ℍ)
  localDisjoint : LocalDisjoint G
  compact_orbits : ∃ K : Set ℍ, IsCompact K ∧ ∀ z, ∃ g : G, ∃ u ∈ K,
    (g : ℍ ≃ᵢ ℍ) u = z

/-- Every connected compact Hausdorff space with a positive Möbius atlas
has a developed cover by the native upper half-plane. -/
theorem exists_developedCover {X : Type u} [TopologicalSpace X] [ConnectedSpace X]
    [T2Space X] [CompactSpace X] (A : MobiusAtlas.{u, v} X) :
    Nonempty (DevelopedCover X A) := by
  classical
  let x : X := Classical.choice inferInstance
  obtain ⟨i, hi⟩ := A.cover x
  obtain ⟨F, _, he⟩ := exists_development A (mark A i 1 ⟨x, hi⟩)
  let pr := base A ∘ F
  obtain ⟨hcov, hsurj, hloc⟩ := development_projection A F he
  have hf (z w : ℍ) : pr z = pr w ↔
      ∃ g : positiveDeck pr, (g : ℍ ≃ᵢ ℍ) z = w := fiber_eq_iff A F he z w
  exact ⟨⟨pr, positiveDeck pr, hcov, hsurj, hloc, hf, fun g => (mem_positiveDeck.mp g.property).1,
    positiveDeck_localDisjoint hcov, exists_compact_window hcov hsurj hf⟩⟩

end Bolza.ThetaFamily.Developing.DevelopedCover
