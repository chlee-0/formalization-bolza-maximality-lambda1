/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.MidpointGeometry
public import Bolza.R2EOctagonBelyiSide.SideHalfTurn
public import Bolza.R2EOctagonBelyiSide.Vertex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The paired endpoints of the outside arc, in the normalized coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.SectorVertices

open scoped UpperHalfPlane
open Bolza.R2AOctagonGenerators.MatrixBase (a b theta u uInv uInv_eq_inv)
open Bolza.R2EOctagonBelyiSide.Action (h)
open Bolza.R2EOctagonBelyiSide.CompactBisectors (modulusSq modulusSq_eq u_pos)
open Bolza.R2EOctagonBelyiSide.MidpointGeometry (u_square)
open Bolza.R2EOctagonBelyiSide.SideHalfTurn (halfTurn_side_coordinates)
open Bolza.R2EOctagonBelyiSide.Vertex
open WPNativeBolzaEvaluation (systole systole_pos)

private theorem a_pos : 0 < a := by unfold a; positivity

private theorem cos_pos : 0 < Real.cos theta :=
  Real.cos_pos_of_mem_Ioo
    ⟨by unfold theta; linarith [Real.pi_pos], by unfold theta; linarith [Real.pi_pos]⟩

private theorem sin_eq : Real.sin theta = Real.cos theta / a :=
  (eq_div_iff a_pos.ne').mpr (by rw [mul_comm]; exact a_mul_s)

theorem vertex_re_formula : vertex.re = 1 / a - u := by
  rw [vertex_re, vertexReal, sin_eq, uInv_eq_inv]
  field_simp [a_pos.ne', u_pos.ne', cos_pos.ne'] <;> ring

theorem vertex_im_formula : vertex.im = u / a := by
  rw [vertex_im, vertexImag, sin_eq, uInv_eq_inv]
  field_simp [a_pos.ne', u_pos.ne', cos_pos.ne'] <;> ring

theorem vertex_modulusSq : modulusSq vertex = u ^ 2 := by
  have hx : (1 / a - u) * a = 1 - u * a := by field_simp [a_pos.ne'] <;> ring
  have hy : u / a * a = u := div_mul_cancel₀ u a_pos.ne'
  apply mul_right_cancel₀ (pow_ne_zero 2 a_pos.ne')
  rw [modulusSq_eq, vertex_re_formula, vertex_im_formula]
  rw [add_mul, ← mul_pow, ← mul_pow, hx, hy]
  linear_combination u_square

theorem vertex_horizontal : a * (2 * vertex.re) = -(u ^ 2 - 1) := by
  rw [vertex_re_formula]
  have ha : a * (1 / a) = 1 := by field_simp [a_pos.ne']
  linear_combination 2 * ha + u_square

theorem point_eq_of_modulusSq_re {w z : ℍ} (hmod : modulusSq w = modulusSq z)
    (hre : w.re = z.re) : w = z := by
  have hs : w.im ^ 2 = z.im ^ 2 := by
    rw [modulusSq_eq, modulusSq_eq, hre] at hmod
    linarith only [hmod]
  exact UpperHalfPlane.ext_re_im hre ((sq_eq_sq₀ w.im_pos.le z.im_pos.le).mp hs)

theorem side_endpoints {z : ℍ} (hmod : modulusSq z = u ^ 2)
    (habs : |a * (2 * z.re)| = u ^ 2 - 1) :
    z = vertex ∨ z = (h : ℍ ≃ᵢ ℍ) vertex := by
  have ha : (2 * a : ℝ) ≠ 0 := mul_ne_zero (by positivity) a_pos.ne'
  rcases le_total 0 (a * (2 * z.re)) with hp | hn
  · rw [abs_of_nonneg hp] at habs
    obtain ⟨hr, hi⟩ := halfTurn_side_coordinates vertex vertex_modulusSq
    have hm : modulusSq ((h : ℍ ≃ᵢ ℍ) vertex) = modulusSq vertex := by
      rw [modulusSq_eq, modulusSq_eq, hr, hi, neg_sq]
    refine Or.inr (point_eq_of_modulusSq_re (hmod.trans (vertex_modulusSq.symm.trans hm.symm)) ?_)
    rw [hr]
    apply mul_left_cancel₀ ha
    linear_combination habs + vertex_horizontal
  · rw [abs_of_nonpos hn] at habs
    refine Or.inl (point_eq_of_modulusSq_re (hmod.trans vertex_modulusSq.symm) ?_)
    apply mul_left_cancel₀ ha
    linear_combination -habs - vertex_horizontal

theorem center_vertex_cosh : Real.cosh (dist Points.center vertex) = a ^ 2 := by
  rw [dist_comm, UpperHalfPlane.cosh_dist']
  simp only [Points.center, UpperHalfPlane.I_re, UpperHalfPlane.I_im, sub_zero, one_pow, mul_one]
  rw [← modulusSq_eq, vertex_modulusSq, vertex_im_formula, u_square]
  field_simp [a_pos.ne', u_pos.ne'] <;> ring

theorem center_vertex_dist_lt_systole : dist Points.center vertex < systole := by
  apply (Real.cosh_strictMonoOn.lt_iff_lt dist_nonneg systole_pos.le).mp
  rw [center_vertex_cosh, SystoleTrace.cosh_systole]
  unfold a
  nlinarith only [Bolza.BolzaQuaternionOrder.sqrt2_mul, Real.sqrt_nonneg 2]

theorem vertex_ne_center : vertex ≠ Points.center := by
  have hb : 0 < b := Real.sqrt_pos.mpr (by
    change 0 < 2 + 2 * Real.sqrt 2
    positivity)
  have hi : 1 < u / a :=
    (lt_div_iff₀ a_pos).mpr (by unfold u; linarith only [hb])
  intro he
  have him := congrArg UpperHalfPlane.im he
  rw [vertex_im_formula, UpperHalfPlane.I_im] at him
  exact hi.ne him.symm

end Bolza.R2EOctagonBelyiSide.SectorVertices
