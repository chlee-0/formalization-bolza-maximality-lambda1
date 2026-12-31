/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.ClosedGeodesicsLoops

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.IsometricLift

open Model ClosedGeodesicsLoops Topology
open scoped UpperHalfPlane

/-- The two commuting lifts compose to the identity on the first cover by
uniqueness of the lift with a prescribed base point. -/
theorem lift_leftInverse (X Y : Surface) (F : X.carrier ≃ₜ Y.carrier)
    (g k : C(ℍ, ℍ)) (a b : ℍ)
    (hg : ∀ z, Y.projection (g z) = F (X.projection z))
    (hk : ∀ z, X.projection (k z) = F.symm (Y.projection z))
    (hga : g a = b) (hkb : k b = a) : Function.LeftInverse k g := by
  have hproj : X.projection ∘ (fun z => k (g z)) = X.projection ∘ id := by
    funext z
    change X.projection (k (g z)) = X.projection z
    rw [hk, hg, F.symm_apply_apply]
  have he := (projection_covering X).eq_of_comp_eq (g₁ := fun z => k (g z)) (g₂ := id)
    (k.continuous.comp g.continuous) continuous_id hproj a (by
      change k (g a) = a
      rw [hga, hkb])
  exact congrFun he

/-- Uniqueness on the other cover gives the second inverse law. -/
theorem lift_rightInverse (X Y : Surface) (F : X.carrier ≃ₜ Y.carrier)
    (g k : C(ℍ, ℍ)) (a b : ℍ)
    (hg : ∀ z, Y.projection (g z) = F (X.projection z))
    (hk : ∀ z, X.projection (k z) = F.symm (Y.projection z))
    (hga : g a = b) (hkb : k b = a) : Function.RightInverse k g :=
  lift_leftInverse Y X F.symm k g b a hk hg hkb hga

/-- The lifts of the two composites, based at compatible points, are inverse
homeomorphisms of the native half-plane. -/
theorem exists_liftHomeomorph (X Y : Surface) (F : X.carrier ≃ₜ Y.carrier)
    (a b : ℍ) (hab : F (X.projection a) = Y.projection b) :
    ∃ g : ℍ ≃ₜ ℍ, g a = b ∧
      (∀ z, Y.projection (g z) = F (X.projection z)) ∧
      (∀ z, X.projection (g.symm z) = F.symm (Y.projection z)) := by
  have covX := projection_covering X
  have covY := projection_covering Y
  let forward : C(ℍ, Y.carrier) := ⟨F ∘ X.projection, F.continuous.comp covX.continuous⟩
  let backward : C(ℍ, X.carrier) := ⟨F.symm ∘ Y.projection, F.symm.continuous.comp covY.continuous⟩
  have hba : X.projection a = F.symm (Y.projection b) := by
    rw [← hab, F.symm_apply_apply]
  obtain ⟨g, hga, hg⟩ := (covY.existsUnique_continuousMap_lifts forward a b hab.symm).exists
  obtain ⟨k, hkb, hk⟩ := (covX.existsUnique_continuousMap_lifts backward b a hba).exists
  have hg' (z : ℍ) : Y.projection (g z) = F (X.projection z) := congrFun hg z
  have hk' (z : ℍ) : X.projection (k z) = F.symm (Y.projection z) := congrFun hk z
  let lift : ℍ ≃ₜ ℍ :=
    { toFun := g
      invFun := k
      left_inv := lift_leftInverse X Y F g k a b hg' hk' hga hkb
      right_inv := lift_rightInverse X Y F g k a b hg' hk' hga hkb
      continuous_toFun := g.continuous
      continuous_invFun := k.continuous }
  exact ⟨lift, hga, hg', hk'⟩

end Bolza.PaperSkeleton.IsometricLift
