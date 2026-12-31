/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPolygons.Coordinates
public import Bolza.ThinPartFermi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.FermiCollarMonotonicity

open scoped UpperHalfPlane
open Bolza.HyperbolicPolygons.Coordinates (coord)

/-- The project's scale-one Fermi lift in the Lorentz frame of the vertical
cuff. Its coordinates are ordered as normal, tangential, and time. -/
theorem coord_fermiLift (w s : ℝ) :
    coord (Bolza.ThinPartFermi.lift 1 (w, s)) =
      (Real.sinh w, Real.cosh w * Real.sinh s, Real.cosh w * Real.cosh s) := by
  let p := Bolza.ThinPartFermi.lift 1 (w, s)
  have hratio : p.re / p.im = Real.sinh w := Bolza.ThinPartFermi.lift_ratio 1 (w, s)
  have hy : p.im = Real.exp s / Real.cosh w := by
    simp [p, Bolza.ThinPartFermi.lift_im, Bolza.ThinPartFermi.y, Bolza.ThinPartFermi.scale]
  have hnorm : p.re ^ 2 + p.im ^ 2 = Real.exp s ^ 2 := by
    rw [(div_eq_iff p.im_ne_zero).mp hratio, hy]
    have hw : Real.sinh w ^ 2 + 1 = Real.cosh w ^ 2 := by
      linarith only [Real.cosh_sq_sub_sinh_sq w]
    calc
      _ = (Real.exp s / Real.cosh w) ^ 2 * (Real.sinh w ^ 2 + 1) := by ring
      _ = Real.exp s ^ 2 := by rw [hw]; field_simp [(Real.cosh_pos w).ne']
  refine Prod.ext hratio (Prod.ext ?_ ?_)
  · change (p.re ^ 2 + p.im ^ 2 - 1) / (2 * p.im) = Real.cosh w * Real.sinh s
    rw [hnorm, hy, Real.sinh_eq s, Real.exp_neg]
    field_simp [(Real.cosh_pos w).ne', (Real.exp_pos s).ne'] <;> ring
  · change (p.re ^ 2 + p.im ^ 2 + 1) / (2 * p.im) = Real.cosh w * Real.cosh s
    rw [hnorm, hy, Real.cosh_eq s, Real.exp_neg]
    field_simp [(Real.cosh_pos w).ne', (Real.exp_pos s).ne'] <;> ring

end Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.FermiCollarMonotonicity

namespace Bolza.ThetaFamily.Dumbbell.DistortionFermiRadial

open scoped UpperHalfPlane
open ThinPartFermi (lift lift_re lift_im x y scale)
open HyperbolicPolygons.Coordinates (coord form form_coord)
open PaperSkeleton.SurfaceTheta.DoubleTrial.FermiCollarMonotonicity (coord_fermiLift)

theorem lift_rescale (ell r t : ℝ) :
    lift ell (r, t) = lift 1 (r, ell * t) := by
  apply UpperHalfPlane.ext_re_im <;> simp only [lift_re, lift_im, x, y, scale, one_mul]

private theorem cosh_dist_fermi (ell r s θ η : ℝ) :
    Real.cosh (dist (lift ell (r, θ)) (lift ell (s, η))) =
      Real.cosh (r - s) + Real.cosh r * Real.cosh s * (Real.cosh (ell * (θ - η)) - 1) := by
  calc
    _ = -form (coord (lift ell (r, θ))) (coord (lift ell (s, η))) := by rw [form_coord, neg_neg]
    _ = _ := by
      rw [lift_rescale ell r θ, lift_rescale ell s η,
        coord_fermiLift r (ell * θ), coord_fermiLift s (ell * η),
        show ell * (θ - η) = ell * θ - ell * η by ring]
      simp only [form, Real.cosh_sub]
      ring

/-- Signed radial distance is bounded by native hyperbolic distance in
the Fermi plane. The ambient angular separation contributes a
nonnegative term to the cosh-distance formula. -/
theorem abs_radial_sub_le_dist (ell r s θ η : ℝ) :
    |r - s| ≤ dist (lift ell (r, θ)) (lift ell (s, η)) := by
  apply (Real.cosh_strictMonoOn.le_iff_le (abs_nonneg _) dist_nonneg).mp
  rw [Real.cosh_abs, cosh_dist_fermi]
  exact le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (Real.cosh_pos r).le (Real.cosh_pos s).le)
      (sub_nonneg.mpr (Real.one_le_cosh _)))

end Bolza.ThetaFamily.Dumbbell.DistortionFermiRadial
