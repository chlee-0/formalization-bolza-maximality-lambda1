/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.MidpointGeometry
public import Bolza.R2EOctagonBelyiSide.TriangleSector
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact distance bounds on the closed double sector. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.SectorDistance

open scoped UpperHalfPlane
open Bolza.R2AOctagonGenerators.MatrixBase (a u)
open Bolza.R2EOctagonBelyiSide.CompactBisectors (modulusSq modulusSq_eq u_pos vertical_re vertical_im)
open Bolza.R2EOctagonBelyiSide.MidpointGeometry (midpoint_cosh u_square)
open Bolza.R2EOctagonBelyiSide.TriangleSector (doubledSector)
open WPNativeBolzaEvaluation (systole)

private theorem a_pos : 0 < a := by
  unfold a
  positivity

theorem systole_eq_twice_midpoint : systole = 2 * dist Points.center Points.midpoint :=
  MidpointGeometry.systole_eq_twice_midpoint

theorem modulusSq_ge_one {z : ℍ} (hz : z ∈ doubledSector) : 1 ≤ modulusSq z := by
  have hs : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hp : 0 ≤ (Real.sqrt 2 - 1) * (modulusSq z - 1) := (abs_nonneg _).trans hz.1
  by_contra! h
  exact (not_lt_of_ge hp) (mul_neg_of_pos_of_neg (sub_pos.mpr hs) (sub_neg.mpr h))

theorem horizontal_bound {z : ℍ} (hz : z ∈ doubledSector) :
    |a * (2 * z.re)| ≤ modulusSq z - 1 := by
  have ha : a * (Real.sqrt 2 - 1) = 1 := by
    unfold a
    linear_combination Bolza.BolzaQuaternionOrder.sqrt2_mul
  rw [abs_mul, abs_of_pos a_pos]
  calc
    _ ≤ a * ((Real.sqrt 2 - 1) * (modulusSq z - 1)) := mul_le_mul_of_nonneg_left hz.1 a_pos.le
    _ = _ := by rw [← mul_assoc, ha, one_mul]

private theorem distance_square_gap (z : ℍ) :
    (2 * u * a * z.im) ^ 2 - (modulusSq z + u ^ 2) ^ 2 =
      u ^ 2 * ((modulusSq z - 1) ^ 2 - (a * (2 * z.re)) ^ 2) +
        (u ^ 2 + 1) * (modulusSq z - 1) * (u ^ 2 - modulusSq z) := by
  have him : z.im ^ 2 = modulusSq z - z.re ^ 2 := by rw [modulusSq_eq]; ring
  have hu : 4 * u ^ 2 * a ^ 2 = (u ^ 2 + 1) ^ 2 := by rw [u_square]; ring
  calc
    _ = 4 * u ^ 2 * a ^ 2 * (modulusSq z - z.re ^ 2) - (modulusSq z + u ^ 2) ^ 2 := by
      rw [← him]
      ring
    _ = _ := by linear_combination modulusSq z * hu

private theorem distance_square_gap_nonneg {z : ℍ} (hz : z ∈ doubledSector) :
    0 ≤ (modulusSq z - 1) ^ 2 - (a * (2 * z.re)) ^ 2 := by
  have h := (sq_le_sq₀ (abs_nonneg (a * (2 * z.re)))
    (sub_nonneg.mpr (modulusSq_ge_one hz))).mpr (horizontal_bound hz)
  rw [sq_abs] at h
  exact sub_nonneg.mpr h

theorem midpoint_cosh_formula (z : ℍ) :
    Real.cosh (dist z Points.midpoint) = (modulusSq z + u ^ 2) / (2 * z.im * u) := by
  rw [UpperHalfPlane.cosh_dist']
  simp only [Points.midpoint, vertical_re, vertical_im, sub_zero, modulusSq_eq, add_assoc]

theorem midpoint_distance_bound {z : ℍ} (hz : z ∈ doubledSector) :
    dist z Points.midpoint ≤ dist Points.center Points.midpoint := by
  have hz1 := sub_nonneg.mpr (modulusSq_ge_one hz)
  have hgap : 0 ≤ (2 * u * a * z.im) ^ 2 - (modulusSq z + u ^ 2) ^ 2 := by
    rw [distance_square_gap]
    exact add_nonneg (mul_nonneg (sq_nonneg u) (distance_square_gap_nonneg hz))
      (mul_nonneg (mul_nonneg (by positivity) hz1) (sub_nonneg.mpr hz.2))
  have hprod : 0 < 2 * u * a * z.im :=
    mul_pos (mul_pos (mul_pos (by positivity) u_pos) a_pos) z.im_pos
  have hle : modulusSq z + u ^ 2 ≤ 2 * u * a * z.im := by
    apply (sq_le_sq₀ (add_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)) hprod.le).mp
    exact sub_nonneg.mp hgap
  apply (Real.cosh_strictMonoOn.le_iff_le dist_nonneg dist_nonneg).mp
  rw [midpoint_cosh, midpoint_cosh_formula]
  apply (div_le_iff₀ (mul_pos (mul_pos (by positivity) z.im_pos) u_pos)).mpr
  exact hle.trans_eq (by ring)

theorem midpoint_distance_eq_boundary {z : ℍ} (hz : z ∈ doubledSector)
    (he : dist z Points.midpoint = dist Points.center Points.midpoint) :
    modulusSq z = 1 ∨ modulusSq z = u ^ 2 ∧ |a * (2 * z.re)| = u ^ 2 - 1 := by
  have hcos := congrArg Real.cosh he
  rw [midpoint_cosh_formula, midpoint_cosh] at hcos
  have hden : 0 < 2 * z.im * u := mul_pos (mul_pos (by positivity) z.im_pos) u_pos
  have heq := (div_eq_iff hden.ne').mp hcos
  have hs0 : 2 * u * a * z.im = modulusSq z + u ^ 2 := calc
    _ = a * (2 * z.im * u) := by ring
    _ = _ := heq.symm
  have hgap := distance_square_gap z
  rw [hs0, sub_self] at hgap
  have hhor := mul_nonneg (sq_nonneg u) (distance_square_gap_nonneg hz)
  have hs1 := sub_nonneg.mpr (modulusSq_ge_one hz)
  have hrad := mul_nonneg (mul_nonneg (show 0 ≤ u ^ 2 + 1 by positivity) hs1)
    (sub_nonneg.mpr hz.2)
  have hr0 : (u ^ 2 + 1) * (modulusSq z - 1) * (u ^ 2 - modulusSq z) = 0 := by
    linarith only [hgap, hhor, hrad]
  have hx0 : (modulusSq z - 1) ^ 2 - (a * (2 * z.re)) ^ 2 = 0 := by
    rw [hr0, add_zero] at hgap
    exact (mul_eq_zero.mp hgap.symm).resolve_left (pow_ne_zero _ u_pos.ne')
  rcases mul_eq_zero.mp hr0 with hh | hh
  · have h1 := (mul_eq_zero.mp hh).resolve_left (show u ^ 2 + 1 ≠ 0 by positivity)
    exact Or.inl (sub_eq_zero.mp h1)
  · have hu := (sub_eq_zero.mp hh).symm
    have ha : |a * (2 * z.re)| = modulusSq z - 1 :=
      (sq_eq_sq₀ (abs_nonneg _) hs1).mp (by rw [sq_abs]; exact (sub_eq_zero.mp hx0).symm)
    exact Or.inr ⟨hu, ha.trans (congrArg (fun m : ℝ => m - 1) hu)⟩

end Bolza.R2EOctagonBelyiSide.SectorDistance
