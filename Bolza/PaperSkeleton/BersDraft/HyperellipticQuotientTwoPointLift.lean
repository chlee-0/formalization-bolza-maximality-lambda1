/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientPositiveLift
import Bolza.PaperSkeleton.ClosedGeodesicsLoops
import Bolza.PaperSkeleton.Straightening.Simplicity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientTwoPointLift

open scoped UpperHalfPlane MatrixGroups
open Metric Set Model ClosedGeodesicsLoops
open Straightening.Simplicity ThinPartUniformizingAction ThetaFamily.DoubleAtlasTransition

private theorem agree_near_line_center (X : Surface) {a b : SL(2, ℝ)}
    (G : ℝ → ℍ) (hG : Isometry G) (h₀ : nativeSL2 a (G 0) = nativeSL2 b (G 0))
    (hproj : ∀ t, X.projection (nativeSL2 a (G t)) = X.projection (nativeSL2 b (G t))) :
    nativeSL2 a = nativeSL2 b := by
  let z := nativeSL2 a (G 0)
  obtain ⟨r, hr, hd⟩ := projection_local_distance X z
  let s := r / 2
  have hs : 0 < s := half_pos hr
  have hs' : s < r := half_lt_self hr
  have ha : nativeSL2 a (G s) ∈ ball z r := by
    change dist (nativeSL2 a (G s)) (nativeSL2 a (G 0)) < r
    rwa [(nativeSL2 a).dist_eq, hG.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hs]
  have hb : nativeSL2 b (G s) ∈ ball z r := by
    change dist (nativeSL2 b (G s)) (nativeSL2 a (G 0)) < r
    rwa [h₀, (nativeSL2 b).dist_eq, hG.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hs]
  have he := hd _ ha _ hb
  rw [hproj s, (intrinsicPseudoMetric X).edist_self] at he
  have hs_ne : G 0 ≠ G s := fun h => hs.ne' (hG.injective h).symm
  exact positive_agree_two a b hs_ne h₀ (edist_eq_zero.mp he.symm)

/-- When two positive lifts agree downstairs on a developed line, match
them at one point by a deck transformation. A nearby second point then
determines the normalized lift. -/
theorem projected_positive_agree_of_line (X : Surface) (a b : SL(2, ℝ))
    (G : ℝ → ℍ) (hG : Isometry G)
    (hproj : ∀ t, X.projection (nativeSL2 a (G t)) = X.projection (nativeSL2 b (G t))) :
    ∀ w, X.projection (nativeSL2 a w) = X.projection (nativeSL2 b w) := by
  obtain ⟨k, hk⟩ := (projection_eq_iff_deck X _ _).mp (hproj 0).symm
  obtain ⟨m, hm⟩ := X.orientation k
  have hdeck (w : ℍ) : X.projection (nativeSL2 (m * b) w) =
      X.projection (nativeSL2 b w) := by
    rw [nativeSL2.map_mul, IsometryEquiv.mul_apply, hm, projection_invariant]
  have hz : nativeSL2 a (G 0) = nativeSL2 (m * b) (G 0) := by
    rw [nativeSL2.map_mul, IsometryEquiv.mul_apply, hm, hk]
  have he := agree_near_line_center X G hG hz (fun t => (hproj t).trans (hdeck (G t)).symm)
  intro w
  rw [he, hdeck]

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientTwoPointLift
