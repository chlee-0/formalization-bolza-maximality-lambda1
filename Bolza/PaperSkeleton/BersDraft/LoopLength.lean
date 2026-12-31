/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.ClosedGeodesicsHomotopy
public import Bolza.PaperSkeleton.ClosedGeodesicsLengths

@[expose] public section

set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.LoopLength

open Model ClosedGeodesics ClosedGeodesicsHomotopy ClosedGeodesicsLengths Geodesics Topology
open scoped ENNReal UpperHalfPlane

/-- A prescribed deck endpoint motion bounds the intrinsic `eVariationOn` of the loop
from below. The inequality also holds when the variation is infinite. -/
theorem translationLength_le_variation_of_lift (X : Surface) (g : X.group) {x : X.carrier}
    (q : Path x x) (G : C(unitInterval, ℍ)) (hG : X.projection ∘ G = q)
    (hend : G 1 = (g : ℍ ≃ᵢ ℍ) (G 0)) :
    ENNReal.ofReal (translationLength X g) ≤ variation X q :=
  ClosedGeodesicsLoops.variation_lower_of_represents X g q ⟨G, hG, hend⟩

/-- On the fixed surface, a marked simple geodesic minimizes intrinsic variation
among loops in its oriented free homotopy class. -/
theorem simpleGeodesic_length_le_variation_of_freeHomotopic (X : Surface)
    (c : SimpleGeodesic X) {x : X.carrier} (q : Path x x)
    (hq : FreeHomotopic X c.path q) : ENNReal.ofReal c.length ≤ variation X q := by
  obtain ⟨g, _, hrep, hlen⟩ := simpleGeodesic_length_eq_translation X c
  rw [hlen]
  exact variation_lower_of_freeHomotopic X g c.path q hrep hq

end Bolza.PaperSkeleton.BersDraft.LoopLength
