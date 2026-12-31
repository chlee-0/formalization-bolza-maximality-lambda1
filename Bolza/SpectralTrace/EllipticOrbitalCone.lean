/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EllipticOrbitalProjectiveData
import Bolza.SpectralTrace.SigmaCapClassesElliptic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.EllipticOrbitalCone

open scoped MatrixGroups
open EllipticOrbitalGeometry EllipticOrbitalProjectiveData SigmaCapClassesElliptic
open BolzaTriangleGeometryPresentation
open BolzaTriangleGeometryBase (edgeHalfTurn edgeHeight inverseEdgeHeight coe_edgeHalfTurn height_sum_mul_sin)
open BolzaTriangleGeometryMirrors (polygon vertex_rotation face_rotation edge_rotation)
open R2AOctagonGenerators.MatrixBase (R theta rotation rotation_inv rotation_pow coe_rotation)
open R2AOctagonGenerators.MatrixRelations (project)

private theorem image_cone (i : Fin 3) :
    projectiveImage (coneRotation i) = polygon.vertexReflectionComp i := by
  change (projectivePresentation
    (nativePresentation.symm (nativePresentation (abstractRotation i))) : PSL(2, ℝ)) = _
  rw [nativePresentation.symm_apply_apply]
  fin_cases i
  · exact projectivePresentation_x
  · exact projectivePresentation_y
  · exact projectivePresentation_z

private theorem alpha_rotation (t : ℝ) : alpha (rotation t) = Real.cos (2 * t) := by
  rw [alpha, trace_eq, Real.cos_two_mul]
  simp only [coe_rotation, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.tail_cons]
  ring

private theorem face_trace : trace (edgeHalfTurn * R) = 1 := by
  simp only [trace_eq, Matrix.SpecialLinearGroup.coe_mul, R, coe_rotation, coe_edgeHalfTurn,
    Matrix.mul_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add, add_zero]
  linear_combination height_sum_mul_sin

private theorem trace_square (A : SL(2, ℝ)) : trace (A ^ 2) = trace A ^ 2 - 2 := by
  have hdet := Matrix.SpecialLinearGroup.det_coe A
  rw [Matrix.det_fin_two] at hdet
  simp only [pow_two, trace_eq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two]
  linear_combination -2 * hdet

/-- The projective trace parameter of the geometric cone powers. -/
theorem cone_alpha (i : Fin 3) (n : ℕ) (hn : 1 ≤ n) (hlt : n < coneOrder i) :
    projectiveAlpha (projectiveImage (coneRotation i ^ n)) =
      Real.cos (2 * Real.pi * (n : ℝ) / (coneOrder i : ℝ)) := by
  rw [map_pow, image_cone]
  fin_cases i
  · change projectiveAlpha (polygon.vertexReflectionComp 0 ^ n) =
      Real.cos (2 * Real.pi * (n : ℝ) / 8)
    rw [vertex_rotation, ← map_inv, ← map_pow, projectiveAlpha_project, R, rotation_inv,
      rotation_pow, alpha_rotation, theta]
    rw [show 2 * ((n : ℝ) * -(Real.pi / 8)) = -(2 * Real.pi * (n : ℝ) / 8) by ring, Real.cos_neg]
  · change n < 3 at hlt
    change projectiveAlpha (polygon.vertexReflectionComp 1 ^ n) =
      Real.cos (2 * Real.pi * (n : ℝ) / 3)
    rw [face_rotation, ← map_pow, projectiveAlpha_project]
    have h : n = 1 ∨ n = 2 := by omega
    rcases h with rfl | rfl
    · rw [pow_one, alpha, face_trace,
        show 2 * Real.pi * ((1 : ℕ) : ℝ) / 3 = Real.pi - Real.pi / 3 by push_cast; ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
      norm_num
    · rw [alpha, trace_square, face_trace,
        show 2 * Real.pi * ((2 : ℕ) : ℝ) / 3 = Real.pi + Real.pi / 3 by push_cast; ring,
        add_comm Real.pi, Real.cos_add_pi, Real.cos_pi_div_three]
      norm_num
  · change n < 2 at hlt
    have h : n = 1 := by omega
    subst n
    change projectiveAlpha (polygon.vertexReflectionComp 2 ^ 1) =
      Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / 2)
    rw [pow_one, edge_rotation, projectiveAlpha_project, alpha, trace_eq]
    simp [coe_edgeHalfTurn, show 2 * Real.pi / 2 = Real.pi by ring, Real.cos_pi]

end Bolza.SpectralTrace.EllipticOrbitalCone
