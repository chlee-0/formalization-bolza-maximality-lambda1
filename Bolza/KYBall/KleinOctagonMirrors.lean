/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinOctagonSquare
import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity
import Bolza.SpectralTrace.BolzaTriangleGeometryChamber

/-! Klein coordinates of the three mirrors in the compact (2,3,8) chamber.
The first axis follows the imaginary axis from the octagon centre to the
edge midpoint. The second axis points into the half-plane with positive
real part. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KleinOctagonMirrors

open scoped UpperHalfPlane
open Bolza.R2AOctagonGenerators.MatrixBase (a b u uInv u_mul_uInv)
open Bolza.R2EOctagonBelyiSide.Points (one_lt_u)
open Bolza.SpectralTrace.BolzaTriangleGeometryBase (edgeHeight edgeHeight_sq)
open Bolza.KYBall.KleinOctagonSquare (chi triangle)
open Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (project)

private theorem chi_mul_a : chi * a = 1 := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold chi a
  nlinarith only [hs]

/-- The type-two vertex has aligned Klein abscissa √χ. -/
theorem edge_abscissa : (u - 1) / (u + 1) = Real.sqrt chi := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hchi : chi * (a + 1) = a - 1 := by
    unfold chi a
    nlinarith only [hs]
  have hu : 0 < u + 1 := by linarith [one_lt_u]
  have hsum : u + uInv = 2 * a := by
    unfold u uInv
    ring
  have hquad : u ^ 2 + 1 = 2 * a * u := by
    nlinarith only [congrArg (fun r : ℝ => u * r) hsum, u_mul_uInv]
  have hnum : (u - 1) ^ 2 = 2 * u * (a - 1) := by linear_combination hquad
  have hden : (u + 1) ^ 2 = 2 * u * (a + 1) := by linear_combination hquad
  have hr : ((u - 1) / (u + 1)) ^ 2 = chi := by
    rw [div_pow, hnum]
    apply (div_eq_iff (pow_ne_zero 2 hu.ne')).2
    rw [hden]
    linear_combination -(2 * u) * hchi
  rw [← hr, Real.sqrt_sq (div_nonneg (sub_nonneg.mpr one_lt_u.le) hu.le)]

/-- Swap the two native projective coordinates so the first axis goes
from the centre to the midpoint on the imaginary axis. -/
def coordinates (z : ℍ) : ThinPartFermi.Plane :=
  ((project z).2, (project z).1)

theorem coordinates_eq (z : ℍ) :
    coordinates z = ((Complex.normSq (z : ℂ) - 1) / (Complex.normSq (z : ℂ) + 1),
      (2 * z.re) / (Complex.normSq (z : ℂ) + 1)) := by
  have hN : 0 < z.re ^ 2 + z.im ^ 2 + 1 := by positivity
  unfold coordinates project HyperbolicPolygons.Coordinates.coord
  simp only [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  change (_ , _) = ((z.re * z.re + z.im * z.im - 1) / (z.re * z.re + z.im * z.im + 1), _)
  rw [← pow_two z.re, ← pow_two z.im]
  apply Prod.ext <;> dsimp only <;> field_simp [z.im_ne_zero, hN.ne'] <;> ring

/-- The strict half-plane, oblique mirror, and midpoint circle inequalities
in the coordinates of `BolzaTriangleGeometryChamber`. -/
def region : Set ℍ :=
  {z | 0 < z.re ∧ 2 * a * z.re < Complex.normSq (z : ℂ) - 1 ∧
    Complex.normSq (z : ℂ) < edgeHeight ^ 2}

/-- The literal inequalities for the Klein quadrature triangle, expressed in
the existing arithmetic coordinates of the same three mirrors. -/
theorem mem_region_iff (z : ℍ) : z ∈ region ↔ coordinates z ∈ triangle := by
  let n := Complex.normSq (z : ℂ)
  have hn : 0 < n + 1 := by
    have h := Complex.normSq_nonneg (z : ℂ)
    dsimp [n]
    linarith
  have hu : 0 < u + 1 := by linarith [one_lt_u]
  have ha : 0 < a := by unfold a; positivity
  have hy : 0 < (2 * z.re) / (n + 1) ↔ 0 < z.re := by
    rw [lt_div_iff₀ hn, zero_mul]
    constructor <;> intro h <;> linarith
  have hp : (n - 1) / (n + 1) < Real.sqrt chi ↔ n < u := by
    rw [← edge_abscissa, div_lt_div_iff₀ hn hu]
    constructor <;> intro h <;> linarith only [show
      (u - 1) * (n + 1) - (n - 1) * (u + 1) = 2 * (u - n) by ring, h]
  have hr : (2 * z.re) / (n + 1) < chi * ((n - 1) / (n + 1)) ↔
      2 * a * z.re < n - 1 := by
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hn,
      ← mul_lt_mul_iff_of_pos_left ha, ← mul_assoc a chi, mul_comm a chi,
      chi_mul_a, one_mul]
    rw [show a * (2 * z.re) = 2 * a * z.re by ring]
  rw [coordinates_eq]
  change (0 < z.re ∧ 2 * a * z.re < n - 1 ∧ n < edgeHeight ^ 2) ↔
    (0 < (n - 1) / (n + 1) ∧ (n - 1) / (n + 1) < Real.sqrt chi ∧
      0 < (2 * z.re) / (n + 1) ∧ (2 * z.re) / (n + 1) < chi * ((n - 1) / (n + 1)))
  rw [edgeHeight_sq, hp, hy, hr, lt_div_iff₀ hn, zero_mul]
  constructor
  · rintro ⟨hz, hoblique, hedge⟩
    exact ⟨(mul_pos (mul_pos two_pos ha) hz).trans hoblique, hedge, hz, hoblique⟩
  · rintro ⟨_, hedge, hz, hoblique⟩
    exact ⟨hz, hoblique, hedge⟩

end Bolza.KYBall.KleinOctagonMirrors

#print axioms Bolza.KYBall.KleinOctagonMirrors.edge_abscissa
#print axioms Bolza.KYBall.KleinOctagonMirrors.coordinates_eq
#print axioms Bolza.KYBall.KleinOctagonMirrors.mem_region_iff
