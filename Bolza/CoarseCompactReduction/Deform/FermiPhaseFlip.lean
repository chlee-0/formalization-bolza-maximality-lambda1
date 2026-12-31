/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.FermiStrips
import all Bolza.ThetaFamily.Dumbbell.DistortionFermiRadial
import Mathlib.Tactic.Ring

public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CoarseCompactReduction.Deform.FermiPhaseFlip

open Real PaperSkeleton.Model PaperSkeleton.ClosedGeodesics
open PaperSkeleton.MetricPants.FermiStrips
open ThetaFamily.Dumbbell.DistortionFermiRadial (cosh_dist_fermi)
open scoped UpperHalfPlane

variable {X : Surface} {g : X.group}

private def reversePhase (t : ℝ) : Equiv.Perm (ℝ × ℝ) where
  toFun := fun p => (p.1, t - p.2)
  invFun := fun p => (p.1, t - p.2)
  left_inv := fun p => Prod.ext rfl (by change t - (t - p.2) = p.2; ring)
  right_inv := fun p => Prod.ext rfl (by change t - (t - p.2) = p.2; ring)

def flipPhase (a : AxisData X g) (t : ℝ) : ℍ ≃ᵢ ℍ where
  toEquiv := (chart a).symm.toEquiv.trans ((reversePhase t).trans (chart a).toEquiv)
  isometry_toFun := Isometry.of_dist_eq fun p q => by
    obtain ⟨⟨d, s⟩, rfl⟩ := (chart a).surjective p
    obtain ⟨⟨e, v⟩, rfl⟩ := (chart a).surjective q
    have he (d s : ℝ) :
        (chart a).symm (chart a (d, s)) = (d, s) := (chart a).symm_apply_apply _
    change dist (chart a (((chart a).symm (chart a (d, s))).1,
        t - ((chart a).symm (chart a (d, s))).2))
      (chart a (((chart a).symm (chart a (e, v))).1, t - ((chart a).symm (chart a (e, v))).2)) = _
    rw [he d s, he e v]
    apply cosh_strictMonoOn.injOn dist_nonneg dist_nonneg
    let f := ThinPartUniformizingAction.nativeSL2 a.matrix
    let ell := translationLength X g
    change cosh (dist (f (ThinPartFermi.lift ell (d, t - s)))
        (f (ThinPartFermi.lift ell (e, t - v)))) =
      cosh (dist (f (ThinPartFermi.lift ell (d, s))) (f (ThinPartFermi.lift ell (e, v))))
    rw [f.dist_eq, f.dist_eq, cosh_dist_fermi, cosh_dist_fermi,
      show ell * (t - s - (t - v)) = -(ell * (s - v)) by ring, cosh_neg]

theorem flipPhase_apply (a : AxisData X g) (t d s : ℝ) :
    flipPhase a t (chart a (d, s)) = chart a (d, t - s) := by
  change chart a (((chart a).symm (chart a (d, s))).1,
    t - ((chart a).symm (chart a (d, s))).2) = _
  rw [(chart a).symm_apply_apply]

end Bolza.CoarseCompactReduction.Deform.FermiPhaseFlip
