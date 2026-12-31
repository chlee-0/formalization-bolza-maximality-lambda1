/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinOctagonMirrors
import Bolza.SpectralTrace.BolzaTriangleGeometryMirrors

/-! Transport of the physical circular mirror to normalized Klein coordinates. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KleinCircularMirror

open Complex
open scoped UpperHalfPlane MatrixGroups ComplexConjugate
open TauCeti.UpperHalfPlane
open Bolza.R2AOctagonGenerators.MatrixBase (u)
open Bolza.R2AOctagonGenerators.MatrixRelations (project)
open Bolza.R2EOctagonBelyiSide.Points (one_lt_u)
open Bolza.SpectralTrace.BolzaTriangleGeometryBase
open Bolza.SpectralTrace.BolzaTriangleGeometryMirrors (polygon circular_mirror_comp_axis)
open KleinOctagonMirrors (coordinates coordinates_eq edge_abscissa)
open KleinOctagonSquare (chi)

def mirror (z : ℍ) : ℍ := geodesicReflection (polygon.sideGeodesic 1) z

theorem coe_mirror (z : ℍ) : (mirror z : ℂ) = (u : ℂ) / conj (z : ℂ) := by
  have he :
      geodesicReflectionComp (polygon.sideGeodesic 1) 1 • imaginaryAxisReflection z =
        mirror z := by
    rw [geodesicReflectionComp_smul, geodesicReflection_one,
      imaginaryAxisReflection_imaginaryAxisReflection]
    rfl
  have hAct : project edgeHalfTurn • imaginaryAxisReflection z =
      edgeHalfTurn • imaginaryAxisReflection z :=
    UpperHalfPlane.pslMk_smul edgeHalfTurn (imaginaryAxisReflection z)
  rw [← he, circular_mirror_comp_axis, hAct, UpperHalfPlane.coe_specialLinearGroup_apply]
  have ha : (inverseEdgeHeight : ℂ) ≠ 0 := by exact_mod_cast inverseEdgeHeight_pos.ne'
  have hz : conj (z : ℂ) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr z.ne_zero
  have haxis : (imaginaryAxisReflection z : ℂ) = -conj (z : ℂ) := by
    apply Complex.ext <;>
      simp [imaginaryAxisReflection_re, imaginaryAxisReflection_im]
  have hscale : (inverseEdgeHeight : ℂ) * (u : ℂ) = (edgeHeight : ℂ) := by
    exact_mod_cast (show inverseEdgeHeight * u = edgeHeight by
      rw [← edgeHeight_sq, pow_two, ← mul_assoc, mul_comm inverseEdgeHeight,
        edgeHeight_mul_inverse, one_mul])
  simp only [coe_edgeHalfTurn, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Algebra.algebraMap_self_apply,
    Complex.ofReal_zero, Complex.ofReal_neg, haxis, zero_mul, zero_add, add_zero,
    mul_neg, neg_div, div_neg, neg_neg]
  simp only [neg_zero, zero_add, neg_div, neg_neg]
  apply (div_eq_div_iff (mul_ne_zero ha hz) hz).mpr
  calc
    _ = ((inverseEdgeHeight : ℂ) * (u : ℂ)) * conj (z : ℂ) := by rw [hscale]
    _ = _ := by ring

private theorem coordinates_mirror (z : ℍ) :
    coordinates (mirror z) =
      ((u ^ 2 - normSq (z : ℂ)) / (u ^ 2 + normSq (z : ℂ)),
       2 * u * z.re / (u ^ 2 + normSq (z : ℂ))) := by
  let n := normSq (z : ℂ)
  have hn : 0 < n := normSq_pos.mpr z.ne_zero
  have hd : 0 < u ^ 2 + n := by positivity
  have hn' : normSq (mirror z : ℂ) = u ^ 2 / n := by
    rw [coe_mirror, normSq_div, normSq_ofReal, normSq_conj]
    change u * u / n = u ^ 2 / n
    rw [pow_two]
  have hx : (mirror z).re = u * z.re / n := by
    rw [← UpperHalfPlane.coe_re, coe_mirror, div_re, normSq_conj]
    simp [n]
  rw [coordinates_eq, hn', hx]
  change (((u ^ 2 / n) - 1) / ((u ^ 2 / n) + 1),
    2 * (u * z.re / n) / ((u ^ 2 / n) + 1)) =
      ((u ^ 2 - n) / (u ^ 2 + n), 2 * u * z.re / (u ^ 2 + n))
  have hsum : u ^ 2 / n + 1 = (u ^ 2 + n) / n := by
    field_simp [hn.ne']
  rw [hsum]
  apply Prod.ext <;> dsimp only <;> field_simp [hn.ne', hd.ne'] <;> ring

def normalized (z : ℍ) : ℝ × ℝ :=
  ((coordinates z).1 / Real.sqrt chi, (coordinates z).2 / Real.sqrt chi)

private theorem rational_formula {U n x : ℝ} (hU : 1 < U) (hn : 0 < n) :
    let c := (U - 1) / (U + 1)
    let p := ((n - 1) / (n + 1) / c, 2 * x / (n + 1) / c)
    let d := 1 + c ^ 2 - 2 * c ^ 2 * p.1
    ((U ^ 2 - n) / (U ^ 2 + n) / c, 2 * U * x / (U ^ 2 + n) / c) =
      ((2 - (1 + c ^ 2) * p.1) / d, (1 - c ^ 2) * p.2 / d) := by
  dsimp only
  have hUsub : U - 1 ≠ 0 := (sub_pos.mpr hU).ne'
  have hUadd : U + 1 ≠ 0 := by linarith
  have hnadd : n + 1 ≠ 0 := by linarith
  have htotal : U ^ 2 + n ≠ 0 := (by positivity : 0 < U ^ 2 + n).ne'
  have hden : 1 + ((U - 1) / (U + 1)) ^ 2 -
        2 * ((U - 1) / (U + 1)) ^ 2 *
          ((n - 1) / (n + 1) / ((U - 1) / (U + 1))) =
      4 * (U ^ 2 + n) / ((U + 1) ^ 2 * (n + 1)) := by
    field_simp [hUsub, hUadd, hnadd] <;> ring
  rw [hden]
  apply Prod.ext <;> dsimp only <;> field_simp [hUsub, hUadd, hnadd, htotal] <;> ring

/-- The arithmetic circle reflection has the same rational formula as
reflection in the side of the normalized Klein octagon. -/
theorem normalized_mirror (z : ℍ) :
    normalized (mirror z) =
      let p := normalized z
      let d := 1 + chi - 2 * chi * p.1
      ((2 - (1 + chi) * p.1) / d, (1 - chi) * p.2 / d) := by
  have hc : 0 ≤ chi := by
    unfold chi
    exact sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by norm_num))
  have hr := Real.sq_sqrt hc
  unfold normalized
  rw [coordinates_mirror, coordinates_eq]
  have h := rational_formula (x := z.re) one_lt_u (normSq_pos.mpr z.ne_zero)
  rw [edge_abscissa] at h
  dsimp only at h ⊢
  rw [hr] at h
  exact h

end Bolza.KYBall.KleinCircularMirror

#print axioms Bolza.KYBall.KleinCircularMirror.coe_mirror
#print axioms Bolza.KYBall.KleinCircularMirror.normalized_mirror
