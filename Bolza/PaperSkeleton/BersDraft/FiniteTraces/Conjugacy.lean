/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Straightening.Carriers

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.FiniteTraces.Conjugacy

open Set Model ClosedGeodesicsLoops Straightening.Carriers
open scoped UpperHalfPlane

/-- Conjugation moves the unique axis carrier by the conjugating deck motion.
Projection identifies the two carriers pointwise under this motion. -/
theorem projected_carrier_eq_of_isConj {X : Surface} {g h : X.group} (hc : IsConj g h) :
    X.projection '' carrier g = X.projection '' carrier h := by
  obtain ⟨k, hk⟩ := isConj_iff.mp hc
  have hp : X.projection ∘ (k : ℍ ≃ᵢ ℍ) = X.projection :=
    funext (projection_invariant X k)
  rw [← hk, carrier_conj, image_image]
  change X.projection '' carrier g = (X.projection ∘ (k : ℍ ≃ᵢ ℍ)) '' carrier g
  rw [hp]

/-- On a class realized by a simple geodesic, this is the projected deck axis. -/
def classTrace (X : Surface) (k : ConjClasses X.group) : Set X.carrier :=
  X.projection '' carrier (Classical.choose (ConjClasses.exists_rep k))

theorem classTrace_mk (X : Surface) (g : X.group) :
    classTrace X (ConjClasses.mk g) = X.projection '' carrier g := by
  unfold classTrace
  exact projected_carrier_eq_of_isConj (ConjClasses.mk_eq_mk_iff_isConj.mp
    (Classical.choose_spec (ConjClasses.exists_rep (ConjClasses.mk g))))

end Bolza.PaperSkeleton.BersDraft.FiniteTraces.Conjugacy
