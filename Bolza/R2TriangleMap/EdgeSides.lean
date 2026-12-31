/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2TriangleMap.PlanarDomain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Signed functions for the three sides in the original upper-half-plane coordinate. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace Bolza.R2TriangleMap.EdgeSides

open scoped UpperHalfPlane
open Bolza.R2AOctagonGenerators.MatrixBase (a u)
open Bolza.R2EOctagonBelyiSide.CompactBisectors (modulusSq)
open Bolza.R2EOctagonBelyiSide.SectorMirrorGluing (boundary)
open Bolza.R2TriangleMap.HalfSector (positiveHalf)
open Bolza.R2TriangleMap.PlanarDomain (openTriangle)

def radial (z : ℍ) : ℝ := (Real.sqrt 2 - 1) * (modulusSq z - 1) - 2 * z.re

def outer (z : ℍ) : ℝ := u ^ 2 - modulusSq z

theorem continuous_radial : Continuous radial :=
  (continuous_const.mul ((Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe).sub
    continuous_const)).sub (continuous_const.mul UpperHalfPlane.continuous_re)

theorem continuous_outer : Continuous outer :=
  continuous_const.sub (Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe)

theorem openTriangle_of_pos {z : ℍ} (hx : 0 < z.re) (hr : 0 < radial z) (ho : 0 < outer z) :
    (z : ℂ) ∈ openTriangle :=
  ⟨z.im_pos, hx, sub_pos.mp hr, sub_pos.mp ho⟩

theorem radial_nonneg (z : positiveHalf) : 0 ≤ radial z := by
  have hz := z.property.1.1
  change |2 * (z : ℍ).re| ≤ (Real.sqrt 2 - 1) * (modulusSq z - 1) at hz
  rw [abs_of_nonneg (mul_nonneg (by norm_num) z.property.2)] at hz
  exact sub_nonneg.mpr hz

theorem outer_nonneg (z : positiveHalf) : 0 ≤ outer z :=
  sub_nonneg.mpr z.property.1.2

theorem radial_eq {z : ℍ} (hz : radial z = 0) :
    (Real.sqrt 2 - 1) * (modulusSq z - 1) = 2 * z.re :=
  sub_eq_zero.mp hz

theorem outer_eq {z : ℍ} (hz : outer z = 0) : modulusSq z = u ^ 2 :=
  (sub_eq_zero.mp hz).symm

theorem boundary_of_radial_zero {z : ℍ} (hx : 0 ≤ z.re) (hr : radial z = 0) : boundary z :=
  Or.inl ((abs_of_nonneg (mul_nonneg (by norm_num) hx)).trans (radial_eq hr).symm)

theorem a_mul_radial_factor : a * (Real.sqrt 2 - 1) = 1 := by
  unfold a
  linear_combination Bolza.BolzaQuaternionOrder.sqrt2_mul

end Bolza.R2TriangleMap.EdgeSides
