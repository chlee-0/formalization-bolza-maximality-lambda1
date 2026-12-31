/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2TriangleMap.ActualCornerCayley
public import Bolza.R2EOctagonBelyiSide.SectorVertices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The outer and radial edges at the positive representative of the octagon vertex. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace Bolza.R2TriangleMap.ActualCornerVertex

open Complex Filter Topology
open scoped UpperHalfPlane ComplexConjugate
open Bolza.R2AOctagonGenerators.MatrixBase (a u)
open Bolza.R2EOctagonBelyiSide.Action (h)
open Bolza.R2EOctagonBelyiSide.CompactBisectors (modulusSq modulusSq_eq)
open Bolza.R2EOctagonBelyiSide.MidpointGeometry (u_square)
open Bolza.R2EOctagonBelyiSide.Points (one_lt_u)
open Bolza.R2EOctagonBelyiSide.SectorVertices
open Bolza.R2EOctagonBelyiSide.SideHalfTurn (halfTurn_side_coordinates)
open Bolza.R2EOctagonBelyiSide.Vertex (vertex)
open Bolza.R2TriangleMap.ActualCornerCayley
open Bolza.R2TriangleMap.EdgeSides
open Bolza.ThinPartCayleySchwarz (toDisk)

/-- The vertex on the positive half of the doubled sector. -/
def positiveVertex : ℍ := (h : ℍ ≃ᵢ ℍ) vertex

private theorem a_gt_one : 1 < a := by
  unfold a
  linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)]

private theorem a_pos : 0 < a := zero_lt_one.trans a_gt_one

private theorem vertex_coordinates :
    positiveVertex.re = u - 1 / a ∧ positiveVertex.im = u / a := by
  obtain ⟨hr, hi⟩ := halfTurn_side_coordinates vertex vertex_modulusSq
  change positiveVertex.re = -vertex.re at hr
  change positiveVertex.im = vertex.im at hi
  rw [vertex_re_formula] at hr
  exact ⟨hr.trans (neg_sub _ _), hi.trans vertex_im_formula⟩

private theorem vertex_axis_pos : 0 < positiveVertex.re := by
  rw [vertex_coordinates.1]
  exact sub_pos.mpr (((div_lt_iff₀ a_pos).mpr (by simpa only [one_mul] using a_gt_one)).trans one_lt_u)

private theorem vertex_modulus : modulusSq positiveVertex = u ^ 2 := by
  rw [← vertex_modulusSq, modulusSq_eq, modulusSq_eq]
  obtain ⟨hr, hi⟩ := halfTurn_side_coordinates vertex vertex_modulusSq
  change positiveVertex.re = -vertex.re at hr
  change positiveVertex.im = vertex.im at hi
  rw [hr, hi, neg_sq]

private theorem vertex_re_scaled : a * positiveVertex.re = a * u - 1 := by
  rw [vertex_coordinates.1, mul_sub, mul_comm a (1 / a), div_mul_cancel₀ _ a_pos.ne']

private theorem vertex_im_scaled : a * positiveVertex.im = u := by
  rw [vertex_coordinates.2, mul_comm, div_mul_cancel₀ _ a_pos.ne']

private theorem vertex_radial : radial positiveVertex = 0 := by
  apply mul_left_cancel₀ a_pos.ne'
  unfold radial
  rw [mul_zero, mul_sub, ← mul_assoc, a_mul_radial_factor, one_mul, vertex_modulus]
  linear_combination u_square - 2 * vertex_re_scaled

private theorem vertex_outer : outer positiveVertex = 0 := by
  rw [outer, vertex_modulus, sub_self]

private theorem vertex_quadratic : positiveVertex.re ^ 2 + positiveVertex.im ^ 2 =
    a * positiveVertex.re + a ^ 2 * positiveVertex.im := by
  rw [← modulusSq_eq, vertex_modulus]
  linear_combination u_square - vertex_re_scaled - a * vertex_im_scaled

private theorem upper_line (w : ℂ) :
    positiveVertex.im *
        ((conj (positiveVertex : ℂ) * w).re - a * (conj (positiveVertex : ℂ) * w).im) =
      (positiveVertex.re + a * positiveVertex.im) *
        (((a : ℂ) - conj (positiveVertex : ℂ)) * w).im := by
  simp only [mul_im, mul_re, sub_re, sub_im, conj_re, conj_im, ofReal_re, ofReal_im,
    zero_sub, neg_neg, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  linear_combination w.im * vertex_quadratic

private theorem upper_side (z : ℍ) :
    (conj (positiveVertex : ℂ) * toDisk positiveVertex z).re -
        a * (conj (positiveVertex : ℂ) * toDisk positiveVertex z).im =
      (a * (positiveVertex.re + a * positiveVertex.im) / denom positiveVertex z) * radial z := by
  apply mul_left_cancel₀ positiveVertex.im_pos.ne'
  rw [upper_line, im_radial_mul_toDisk vertex_radial]
  ring

private theorem lower_side (z : ℍ) :
    (conj (positiveVertex : ℂ) * toDisk positiveVertex z).im =
      (positiveVertex.im / denom positiveVertex z) * outer z := by
  have he := im_outer_mul_toDisk vertex_outer z
  simp only [neg_mul, neg_im] at he
  exact neg_injective he

/-- At the positive vertex the rotated wedge lies between the outer edge and the radial edge. -/
theorem vertex_wedge :
    WedgeSides positiveVertex (conj (positiveVertex : ℂ)) a outer radial UpperHalfPlane.re where
  scalar_ne_zero := (map_ne_zero (starRingEnd ℂ)).mpr positiveVertex.ne_zero
  signed_sides z := ⟨positiveVertex.im / denom positiveVertex z,
    a * (positiveVertex.re + a * positiveVertex.im) / denom positiveVertex z,
    div_pos positiveVertex.im_pos (denom_pos positiveVertex z),
    div_pos (mul_pos a_pos (add_pos vertex_axis_pos (mul_pos a_pos positiveVertex.im_pos)))
      (denom_pos positiveVertex z), lower_side z, upper_side z⟩
  unused_pos := (isOpen_lt continuous_const UpperHalfPlane.continuous_re).mem_nhds vertex_axis_pos

end Bolza.R2TriangleMap.ActualCornerVertex
