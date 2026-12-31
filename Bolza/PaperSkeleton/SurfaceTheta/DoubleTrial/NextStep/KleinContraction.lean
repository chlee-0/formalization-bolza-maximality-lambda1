/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.NextStep.KleinContraction

open scoped UpperHalfPlane
open HyperbolicPolygons.Coordinates (coord form form_coord coord_time_pos)
open ThinPartFermi (Plane)
open KleinDensity (project)

/-- Divide the Lorentz pairing by the two positive time coordinates. -/
private theorem project_pairing (z w : ℍ) :
    1 - ((project z).1 * (project w).1 + (project z).2 * (project w).2) =
      Real.cosh (dist z w) * ((1 / (coord z).2.2) * (1 / (coord w).2.2)) := by
  have hc : Real.cosh (dist z w) = -form (coord z) (coord w) := by
    rw [form_coord, neg_neg]
  rw [hc]
  dsimp only [project, form]
  field_simp [(coord_time_pos z).ne', (coord_time_pos w).ne'] <;> ring

/-- The squared chord is at most 4 (C - 1) / (C + 1).
The two discarded nonnegative terms are the squared reciprocal-time
difference and the squared norm of the sum of the projected points. -/
private theorem chord_bound {p q : Plane} {a b C : ℝ}
    (hp : 1 - (p.1 * p.1 + p.2 * p.2) = a * a)
    (hq : 1 - (q.1 * q.1 + q.2 * q.2) = b * b)
    (hpq : 1 - (p.1 * q.1 + p.2 * q.2) = C * (a * b))
    (hC : 1 ≤ C) :
    ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) * (C + 1) ≤ 4 * (C - 1) := by
  have hd : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ 2 * (C - 1) * (a * b) := by
    nlinarith only [hp, hq, hpq, sq_nonneg (a - b)]
  have hs : 2 * (C + 1) * (a * b) ≤ 4 := by
    nlinarith only [hp, hq, hpq, sq_nonneg (a - b),
      sq_nonneg (p.1 + q.1), sq_nonneg (p.2 + q.2)]
  calc
    _ ≤ 2 * (C - 1) * (a * b) * (C + 1) :=
      mul_le_mul_of_nonneg_right hd (by linarith only [hC])
    _ = (C - 1) * (2 * (C + 1) * (a * b)) := by ring
    _ ≤ (C - 1) * 4 := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hC)
    _ = _ := mul_comm _ _

private theorem sinh_le_cosh_mul {x : ℝ} (hx : 0 ≤ x) :
    Real.sinh x ≤ Real.cosh x * x := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh h
    Real.continuous_sinh.continuousOn (fun t _ => Real.hasDerivAt_sinh t)
  simp only [Real.sinh_zero, sub_zero] at he
  have hle : Real.cosh t ≤ Real.cosh x :=
    Real.cosh_strictMonoOn.monotoneOn ht.1.le hx ht.2.le
  rw [← (eq_div_iff h.ne').mp he]
  exact mul_le_mul_of_nonneg_right hle hx

private theorem half_angle_bound {r : ℝ} (hr : 0 ≤ r) :
    4 * (Real.cosh r - 1) ≤ r ^ 2 * (Real.cosh r + 1) := by
  have hx : 0 ≤ r / 2 := div_nonneg hr zero_le_two
  have hs := pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr hx) (sinh_le_cosh_mul hx) 2
  have hc := Real.cosh_two_mul (r / 2)
  rw [show 2 * (r / 2) = r by ring] at hc
  have h1 : Real.cosh r - 1 = 2 * Real.sinh (r / 2) ^ 2 := by
    linarith only [hc, Real.cosh_sq_sub_sinh_sq (r / 2)]
  have h2 : Real.cosh r + 1 = 2 * Real.cosh (r / 2) ^ 2 := by
    linarith only [hc, Real.cosh_sq_sub_sinh_sq (r / 2)]
  rw [h1, h2]
  nlinarith only [hs]

/-- Euclidean chord estimate in the two literal Klein coordinates. -/
theorem project_chord_sq_le (z w : ℍ) :
    ((project z).1 - (project w).1) ^ 2 + ((project z).2 - (project w).2) ^ 2 ≤
      dist z w ^ 2 := by
  have hz := project_pairing z z
  have hw := project_pairing w w
  simp only [dist_self, Real.cosh_zero, one_mul] at hz hw
  have hc := Real.one_le_cosh (dist z w)
  have hp : 0 < Real.cosh (dist z w) + 1 := by linarith only [hc]
  exact (mul_le_mul_iff_left₀ hp).mp
    ((chord_bound hz hw (project_pairing z w) hc).trans (half_angle_bound dist_nonneg))

/-- The native product metric on Plane is the maximum of the coordinate distances. -/
theorem project_lipschitz : LipschitzWith 1 KleinDensity.project := by
  apply LipschitzWith.mk_one
  intro z w
  have hchord := project_chord_sq_le z w
  have hfirst : ((project z).1 - (project w).1) ^ 2 ≤ dist z w ^ 2 :=
    (le_add_of_nonneg_right (sq_nonneg ((project z).2 - (project w).2))).trans hchord
  have hsecond : ((project z).2 - (project w).2) ^ 2 ≤ dist z w ^ 2 :=
    (le_add_of_nonneg_left (sq_nonneg ((project z).1 - (project w).1))).trans hchord
  simp only [Prod.dist_eq, Real.dist_eq]
  exact max_le (abs_le_of_sq_le_sq hfirst dist_nonneg)
    (abs_le_of_sq_le_sq hsecond dist_nonneg)

#print axioms project_chord_sq_le
#print axioms project_lipschitz

end Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.NextStep.KleinContraction
