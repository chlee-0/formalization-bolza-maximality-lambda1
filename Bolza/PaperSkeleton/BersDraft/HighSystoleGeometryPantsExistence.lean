/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.SystoleGeodesic
import Bolza.PaperSkeleton.BersDraft.PantsExistence
import Bolza.TorusOneHoledCut
import Bolza.TorusTwoHoledGeomMarked

set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryPantsExistence

open Set Model Geodesics Minimum HighSystoleSeparating HyperellipticQuotientG4Cut
open Bolza.TorusOneHoledCut Bolza.TorusTwoHoledGeomMinimum

private theorem hasPants_of_separator {X : GenusTwo} (hCut : TraceCutStatement)
    (hSide : SideInteriorNonempty) (ξ : SimpleGeodesic X.val) (hsep : Separating (X := X) ξ) :
    HasPants X := by
  obtain ⟨α, γ, hα, hγ, hopp⟩ := hSide X ξ hsep
  obtain ⟨l, P, _, _, _⟩ := cut_with_side_curves hCut ξ α γ hα hγ hopp
  exact ⟨l, ⟨P⟩⟩

/-- Start with the ordinary systole. A separating cuff gives a triple
using its two interior sides. Two disjoint nonseparating cuffs give the
third cuff through the connected double cut. -/
theorem pantsExistence_of_cut_and_nonempty (hCut : TraceCutStatement)
    (hSide : SideInteriorNonempty) (hAlpha : AlphaFamilyNonempty)
    (hConnected : DoubleCutConnected) (hBeta : BetaFamilyNonempty) :
    PantsExistence.PantsExistence := by
  intro X
  obtain ⟨c₀, _⟩ := Bolza.PaperSkeleton.SystoleGeodesic.exists_systole_geodesic X.val
  by_cases hsep₀ : Separating (X := X) c₀
  · exact hasPants_of_separator hCut hSide c₀ hsep₀
  · have h₀ : IsPreconnected (range c₀.path)ᶜ := not_not.mp hsep₀
    obtain ⟨α, hα⟩ := hAlpha X c₀ h₀
    by_cases hsepα : Separating (X := X) α
    · exact hasPants_of_separator hCut hSide α hsepα
    · have hαConn : IsPreconnected (range α.path)ᶜ := not_not.mp hsepα
      obtain ⟨β, hβ⟩ := hBeta X c₀ α hα (hConnected X c₀ α h₀ hαConn hα)
      obtain ⟨P, _⟩ := hCut X (Bolza.TorusTwoHoledGeomMarked.cuffs c₀ α β)
        (Bolza.TorusTwoHoledGeomMarked.cuffs_pairwise c₀ α β hα hβ)
      exact ⟨_, ⟨P⟩⟩

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryPantsExistence
