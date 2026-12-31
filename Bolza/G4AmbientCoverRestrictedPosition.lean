/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Geodesics
public import Bolza.PaperSkeleton.ClosedGeodesicsHomotopy
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientCoverRestrictedPosition

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.ClosedGeodesicsHomotopy

/-- Put the embedded representative of the cuff class into finite
position by an ambient move preserving its free homotopy class. This
is the position used to begin intersection minimization. -/
def RestrictedAmbientCoverBandRefinement (X : Surface) : Prop :=
  ∀ {x : X.carrier} (p : Path x x) (ξ : SimpleGeodesic X),
    InjOn p {t : unitInterval | (t : ℝ) < 1} → FreeHomotopic X p ξ.path →
    range p ≠ range ξ.path →
    ∃ H : X.carrier ≃ₜ X.carrier, FreeHomotopic X p (p.map H.continuous) ∧
      (range (p.map H.continuous) ∩ range ξ.path).Finite

end Bolza.G4AmbientCoverRestrictedPosition
