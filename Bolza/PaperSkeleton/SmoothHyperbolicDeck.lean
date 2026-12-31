/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThinPartUniversalCover
import TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Covering.Deck

open Bundle Topology
open scoped ContDiff Manifold UpperHalfPlane

namespace Bolza.PaperSkeleton.SmoothHyperbolicDeck

noncomputable section

local notation "P" => 𝓘(ℝ, ℝ × ℝ)
local notation "C" => 𝓘(ℝ, ℂ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold P ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace P x)]
    (pr : ℍ → M) (cov : IsCoveringMap pr) (surj : Function.Surjective pr)
    (hpr : TauCeti.IsLocalRiemannianIsometry C P pr)

/-- The whole deck action acts by native hyperbolic isometries. -/
def representation : deck pr →* (ℍ ≃ᵢ ℍ) where
  toFun d := (ThinPartUniversalCover.quotient_covering pr cov surj).deckIsometry hpr d
  map_one' := by ext z; rfl
  map_mul' d e := by ext z; rfl

theorem representation_apply (d : deck pr) (z : ℍ) :
    representation pr cov surj hpr d z = d • z := rfl

/-- The full image of the native deck action. -/
def nativeGroup : Subgroup (ℍ ≃ᵢ ℍ) := (representation pr cov surj hpr).range

/-- The orbits of the native deck group are the fibers of the covering. -/
theorem fiber_eq_iff_orbit (z w : ℍ) :
    pr z = pr w ↔ ∃ d : nativeGroup pr cov surj hpr, (d : ℍ ≃ᵢ ℍ) z = w := by
  constructor
  · intro h
    let d := ThinPartUniversalCover.deckOf pr cov z w h
    exact ⟨⟨representation pr cov surj hpr d, ⟨d, rfl⟩⟩,
      ThinPartUniversalCover.deckOf_base pr cov z w h⟩
  · rintro ⟨⟨_, ⟨d, rfl⟩⟩, h⟩
    exact (deck.proj_smul d z).symm.trans (congrArg pr h)

/-- The native action has disjoint sheets as a consequence of the covering. -/
theorem localDisjoint : ThinPartAmbientCharts.LocalDisjoint (nativeGroup pr cov surj hpr) := by
  intro z
  obtain ⟨U, hU, h⟩ := ThinPartUniversalCover.deck_disjoint pr cov surj z
  refine ⟨U, hU, ?_⟩
  rintro ⟨_, ⟨d, rfl⟩⟩ hinter
  have hd : d = 1 := h d hinter
  apply Subtype.ext
  exact (congrArg (representation pr cov surj hpr) hd).trans
    (representation pr cov surj hpr).map_one

/-- The literal native isometry orbit quotient recovers the covered surface. -/
def quotientHomeomorph : ThinPartEmbeddedCollar.Ambient (nativeGroup pr cov surj hpr) ≃ₜ M := by
  let e : ThinPartEmbeddedCollar.Ambient (nativeGroup pr cov surj hpr) ≃ₜ Quotient (Setoid.ker pr) :=
    Homeomorph.Quotient.congrRight (fun z w => (fiber_eq_iff_orbit pr cov surj hpr z w).symm)
  exact e.trans (Topology.IsQuotientMap.homeomorph (f := ⟨pr, cov.continuous⟩)
    (cov.isQuotientMap surj))

end
end Bolza.PaperSkeleton.SmoothHyperbolicDeck

#print axioms Bolza.PaperSkeleton.SmoothHyperbolicDeck.localDisjoint
#print axioms Bolza.PaperSkeleton.SmoothHyperbolicDeck.quotientHomeomorph
