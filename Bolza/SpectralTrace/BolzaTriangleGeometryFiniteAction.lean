/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.BolzaTriangleGeometryCurveAction
public import Bolza.SpectralTrace.BolzaTriangleGeometryIndex

/-! The resulting faithful group of 48 motions on the actual marked Bolza curve. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.BolzaTriangleGeometryFiniteAction

open Topology GluedCurve CurveAtlas
open scoped UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.Action (octagonGroup)
open Bolza.R2EOctagonBelyiSide.Points (center)
open Bolza.SpectralTrace.BolzaTriangleGeometryNormalizer (orientedGroup)
open Bolza.SpectralTrace.BolzaTriangleGeometryQuotient
open Bolza.SpectralTrace.BolzaTriangleGeometryIndex (deckQuotient_card)
open Bolza.SpectralTrace.BolzaTriangleGeometryCurveAction (exists_generated_curve_action)

/-- The action is the one lifted by the explicit `(2,3,8)` group in the actual
cover. Its kernel is the arithmetic deck group and its image has order 48. -/
theorem exists_curve_action_card :
    ∃ (G : WPNativeBolzaEvaluation.Geometry) (act : orientedGroup →* (Space ≃ₜ Space)),
      G.group = octagonGroup ∧ G.projection center = (chart false .zero).symm 0 ∧
        (∀ (g : orientedGroup) (z : ℍ), act g (G.projection z) =
          G.projection ((g : ℍ ≃ᵢ ℍ) z)) ∧
        act.ker = octagonDeck ∧ Nat.card act.range = 48 := by
  obtain ⟨G, act, hgroup, hcenter, hproj, hker⟩ := exists_generated_curve_action
  refine ⟨G, act, hgroup, hcenter, hproj, hker, ?_⟩
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange act).toEquiv, hker]
  exact deckQuotient_card

end Bolza.SpectralTrace.BolzaTriangleGeometryFiniteAction
