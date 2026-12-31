/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.BolzaTriangleGeometryQuotient

/-! A section of the deck projection that sends the identity to the identity. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaLiftTileSection

open BolzaTriangleGeometryNormalizer (orientedGroup)
open BolzaTriangleGeometryQuotient (deckQuotient octagonDeck deckProjection)

def deckRepresentative (d : deckQuotient) : orientedGroup := by
  classical
  exact if d = 1 then 1 else Function.surjInv (QuotientGroup.mk'_surjective octagonDeck) d

theorem deckRepresentative_project (d : deckQuotient) : deckProjection (deckRepresentative d) = d := by
  classical
  by_cases h : d = 1
  · rw [h, deckRepresentative, if_pos rfl, map_one]
  · simpa only [deckRepresentative, if_neg h] using
      Function.rightInverse_surjInv (QuotientGroup.mk'_surjective octagonDeck) d

theorem deckRepresentative_one : deckRepresentative 1 = 1 := by rw [deckRepresentative, if_pos rfl]

end Bolza.SpectralTrace.SigmaLiftTileSection
