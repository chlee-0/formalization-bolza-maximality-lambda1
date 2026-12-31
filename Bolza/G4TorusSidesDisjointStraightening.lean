/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesRepresentativeBicollar
import Bolza.G4AmbientBridgeMinimum
import Bolza.G4TorusSidesBridgeCollars
import Bolza.G4TorusSidesEnlargedAnnulus

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesDisjointStraightening

open Set Topology Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.Geodesics
open Bolza.PaperSkeleton.ClosedGeodesicsHomotopy

/-- The disjoint case of ambient straightening uses the marked bridge
and the exterior half collars of its actual ends. -/
theorem exists_ambient_straightening_of_disjoint {X : GenusTwo}
    (x : X.val.carrier) (q : Path x x) (ξ : SimpleGeodesic X.val)
    (hq : InjOn q {t : unitInterval | (t : ℝ) < 1})
    (hh : FreeHomotopic X.val q ξ.path) (hd : Disjoint (range q) (range ξ.path)) :
    ∃ H : X.val.carrier ≃ₜ X.val.carrier, H '' range q = range ξ.path := by
  obtain ⟨A, E, hE₀, hE₁⟩ :=
    G4AmbientBridgeMinimum.marked_bridge_of_disjoint_minimum ξ q hq hh hd
  obtain ⟨F, hF, hFq⟩ := G4TorusSidesRepresentativeBicollar.exists_representative_bicollar ξ q hq hh
  obtain ⟨L, R, C, D, hL, hR, hC, hD, hsep⟩ :=
    G4TorusSidesBridgeCollars.exists_bridge_half_collars E ξ hF (hFq.trans hE₀.symm) hE₁
  obtain ⟨H, hH, _⟩ := G4TorusSidesEnlargedAnnulus.ambient_straightening_of_bridge (X := X)
    q ξ C E D (hL.trans hE₀) (hR.trans hE₁) (hC.trans hE₀) (hD.trans hE₁) hE₀ hE₁ hsep
  exact ⟨H, hH⟩

end Bolza.G4TorusSidesDisjointStraightening
