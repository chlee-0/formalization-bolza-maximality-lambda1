/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientMetric
import Bolza.PaperSkeleton.IsometricLift
import Bolza.PaperSkeleton.IsometricLiftMetric

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchLift

open PaperSkeleton.Model Hyperelliptic HyperellipticQuotientMetric
open PaperSkeleton.IsometricLift PaperSkeleton.IsometricLiftMetric
open scoped UpperHalfPlane ENNReal NNReal

variable {X : GenusTwo}

/-- Lift the involution to the native half-plane, fixing the specified
representative of the branch point. -/
theorem exists_fixing_isometric_lift (h : Hyperelliptic X) (z : ℍ)
    (hz : h.ι (X.val.projection z) = X.val.projection z) :
    ∃ g : ℍ ≃ᵢ ℍ, g z = z ∧ Function.Involutive g ∧
      ∀ w, X.val.projection (g w) = h.ι (X.val.projection w) := by
  let f := @IsometryEquiv.mk X.val.carrier X.val.carrier
    (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric X.val) h.ι h.ι_isometry
  let F : X.val.carrier ≃ₜ X.val.carrier :=
    @IsometryEquiv.toHomeomorph _ _ (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric X.val) f
  have hF_apply (x : X.val.carrier) : F x = h.ι x := rfl
  have hF : @Isometry X.val.carrier X.val.carrier
      (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric X.val) F := by
    intro x y
    change intrinsicEDist X.val (F x) (F y) = intrinsicEDist X.val x y
    rw [hF_apply x, hF_apply y]
    exact h.ι_isometry x y
  have hFz : F (X.val.projection z) = X.val.projection z := (hF_apply _).trans hz
  obtain ⟨L, hLz, hL, hLi⟩ := exists_liftHomeomorph X.val X.val F z z hFz
  let g : ℍ ≃ᵢ ℍ := { L.toEquiv with isometry_toFun := lift_isometry X.val X.val F hF L hL hLi }
  have hg (w : ℍ) : X.val.projection (g w) = h.ι (X.val.projection w) :=
    (hL w).trans (hF_apply _)
  have hgz : g z = z := hLz
  have hproj : X.val.projection ∘ (fun w => g (g w)) = X.val.projection ∘ id := by
    funext w
    change X.val.projection (g (g w)) = X.val.projection w
    rw [hg, hg, h.ι_invol]
  have hgg := (PaperSkeleton.ClosedGeodesicsLoops.projection_covering X.val).eq_of_comp_eq
    (g₁ := fun w => g (g w)) (g₂ := id) (g.continuous.comp g.continuous) continuous_id
    hproj z (by change g (g z) = z; simp only [hgz])
  exact ⟨g, hgz, congrFun hgg, hg⟩

/-- The native fixed-point identity expressed in finite distance. -/
theorem finite_halfTurn_radius (h : Hyperelliptic X) (p : X.val.carrier) (hp : h.ι p = p) :
    letI := intrinsicFiniteMetric X.val
    ∃ r : ℝ, 0 < r ∧ ∀ x, dist p x < r → dist x (h.ι x) = 2 * dist p x := by
  letI := intrinsicFiniteMetric X.val
  obtain ⟨r, hr, hlocal⟩ := h.local_halfTurn p hp
  refine ⟨(r : ℝ), hr, fun x hx => ?_⟩
  have hlt : intrinsicEDist X.val p x < (r : ℝ≥0∞) := by
    rw [← edist_intrinsicFiniteMetric X.val p x, edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mpr hx
  change (intrinsicEDist X.val x (h.ι x)).toReal = 2 * (intrinsicEDist X.val p x).toReal
  rw [hlocal x hlt, ENNReal.toReal_mul, ENNReal.toReal_ofNat]

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchLift
