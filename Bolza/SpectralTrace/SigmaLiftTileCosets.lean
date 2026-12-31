/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SigmaLiftTileSection

/-! Representatives of the cosets of the native deck group in the oriented group. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaLiftTileCosets

open BolzaTriangleGeometryNormalizer (orientedGroup octagon_le_orientedGroup)
open BolzaTriangleGeometryQuotient (deckQuotient octagonDeck deckProjection)
open R2EOctagonBelyiSide.Action (octagonGroup)
open SigmaLiftTileSection (deckRepresentative deckRepresentative_project)
open scoped UpperHalfPlane

abbrev includeDeck : octagonGroup →* orientedGroup :=
  Subgroup.inclusion octagon_le_orientedGroup

theorem includeDeck_project (g : octagonGroup) : deckProjection (includeDeck g) = 1 :=
  (QuotientGroup.eq_one_iff (includeDeck g)).mpr g.property

theorem exists_decomposition (g : orientedGroup) :
    ∃ (k : octagonGroup) (d : deckQuotient), g = includeDeck k * deckRepresentative d := by
  let d := deckProjection g
  let a := g * (deckRepresentative d)⁻¹
  have ha : deckProjection a = 1 := by
    change deckProjection (g * (deckRepresentative d)⁻¹) = 1
    rw [map_mul, map_inv, deckRepresentative_project, mul_inv_cancel]
  have hk : a ∈ octagonDeck := (QuotientGroup.eq_one_iff a).mp ha
  refine ⟨⟨a.val, hk⟩, d, ?_⟩
  have he : includeDeck ⟨a.val, hk⟩ = a := Subtype.ext rfl
  rw [he]
  simp only [a, mul_assoc, inv_mul_cancel, mul_one]

theorem includeDeck_injective : Function.Injective includeDeck := by
  intro k l h
  apply Subtype.ext
  exact congrArg (fun a : orientedGroup => (a : ℍ ≃ᵢ ℍ)) h

end Bolza.SpectralTrace.SigmaLiftTileCosets
