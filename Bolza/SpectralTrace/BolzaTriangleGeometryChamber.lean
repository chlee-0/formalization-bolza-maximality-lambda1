/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.BolzaTriangleGeometryBase
public import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex
import Bolza.R2EOctagonBelyiSide.Vertex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.UpperHalfPlane.Triangle
import TauCeti.Topology.Circle.Metric

/-!
The compact chamber in the actual octagon coordinates. Its two nonvertical
mirrors are semicircles with centres a and 0 and radii csc theta and sqrt u.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.BolzaTriangleGeometryChamber

open scoped UpperHalfPlane
open Bolza.R2AOctagonGenerators.MatrixBase (a theta)
open Bolza.R2EOctagonBelyiSide.Points (center vertical)
open Bolza.SpectralTrace.BolzaTriangleGeometryBase
open TauCeti.UpperHalfPlane

def radius : ℝ := (Real.sin theta)⁻¹

private theorem radius_pos : 0 < radius := inv_pos.2 sin_theta_pos

private theorem radius_eq_height_sum : radius = edgeHeight + inverseEdgeHeight := by
  apply mul_right_cancel₀ sin_theta_pos.ne'
  rw [radius, inv_mul_cancel₀ sin_theta_pos.ne', height_sum_mul_sin]

private theorem radius_sq : radius ^ 2 = a ^ 2 + 1 := by
  have hcos : a ^ 2 * Real.sin theta ^ 2 = Real.cos theta ^ 2 := by
    rw [← mul_pow, Bolza.R2EOctagonBelyiSide.Vertex.a_mul_s]
  unfold radius
  field_simp [sin_theta_pos.ne']
  linear_combination -(Real.sin_sq_add_cos_sq theta) - hcos

private theorem a_pos : 0 < a := by
  unfold a
  positivity

private theorem circle_cosine_rule :
    (a - 0) ^ 2 = radius ^ 2 + edgeHeight ^ 2 -
      2 * radius * edgeHeight * Real.cos (Real.pi / 3) := by
  have hprod : radius * edgeHeight = edgeHeight ^ 2 + 1 := by
    rw [radius_eq_height_sum]
    linear_combination edgeHeight_mul_inverse
  rw [radius_sq, Real.cos_pi_div_three]
  linear_combination hprod

theorem exists_faceCenter :
    ∃ z : ℍ, 0 < z.re ∧ Complex.normSq ((z : ℂ) - (a : ℂ)) = radius ^ 2 ∧
      Complex.normSq (z : ℂ) = edgeHeight ^ 2 ∧
        Real.arccos ((z.re - a) / radius) - Real.arccos (z.re / edgeHeight) = Real.pi / 3 := by
  obtain ⟨x, y, hy, h₁, h₂, hγ⟩ :=
    TauCeti.exists_arccos_sub_arccos_eq radius_pos edgeHeight_pos
      (by linarith [Real.pi_pos] : 0 < Real.pi / 3) (by linarith [Real.pi_pos])
      (by simpa using a_pos : 0 < a - 0) circle_cosine_rule
  refine ⟨⟨⟨x, y⟩, hy⟩, ?_, ?_, ?_, ?_⟩
  · change 0 < x
    have hp : 0 < edgeHeight ^ 2 - 1 := by
      nlinarith [one_lt_edgeHeight, sq_nonneg (edgeHeight - 1)]
    have hx : 2 * a * x = edgeHeight ^ 2 - 1 := by
      linear_combination h₂ - h₁ - radius_sq
    apply (mul_pos_iff_of_pos_left (mul_pos two_pos a_pos)).mp
    rwa [hx]
  · change Complex.normSq ((⟨x, y⟩ : ℂ) - (a : ℂ)) = radius ^ 2
    rw [Complex.normSq_apply]
    change (x - a) * (x - a) + (y - 0) * (y - 0) = radius ^ 2
    linear_combination h₁
  · change Complex.normSq (⟨x, y⟩ : ℂ) = edgeHeight ^ 2
    rw [Complex.normSq_apply]
    change x * x + y * y = edgeHeight ^ 2
    linear_combination h₂
  · change Real.arccos ((x - a) / radius) - Real.arccos (x / edgeHeight) = Real.pi / 3
    simpa only [sub_zero] using hγ

/-- The upper half-plane intersection of the two nonvertical mirrors. -/
def faceCenter : ℍ := Classical.choose exists_faceCenter

private theorem faceCenter_spec :
    0 < faceCenter.re ∧ Complex.normSq ((faceCenter : ℂ) - (a : ℂ)) = radius ^ 2 ∧
      Complex.normSq (faceCenter : ℂ) = edgeHeight ^ 2 ∧
        Real.arccos ((faceCenter.re - a) / radius) -
          Real.arccos (faceCenter.re / edgeHeight) = Real.pi / 3 :=
  Classical.choose_spec exists_faceCenter

theorem faceCenter_re_pos : 0 < faceCenter.re := faceCenter_spec.1

theorem faceCenter_on_edgeCircle : Complex.normSq (faceCenter : ℂ) = edgeHeight ^ 2 :=
  faceCenter_spec.2.2.1

theorem faceCenter_on_vertexCircle :
    Complex.normSq ((faceCenter : ℂ) - (a : ℂ)) = a ^ 2 + 1 :=
  faceCenter_spec.2.1.trans radius_sq

theorem edgeMidpoint_eq_geodesicLine :
    edgeMidpoint = geodesicLine 1 (Real.log edgeHeight) := by
  apply UpperHalfPlane.coe_injective
  rw [coe_geodesicLine_one_log edgeHeight_pos]
  apply Complex.ext <;> simp [edgeMidpoint, vertical, Complex.mul_re, Complex.mul_im]

private theorem log_height_pos : 0 < Real.log edgeHeight := Real.log_pos one_lt_edgeHeight

private theorem center_circle :
    Complex.normSq ((center : ℂ) - (a : ℂ)) = radius ^ 2 ∧
      UpperHalfPlane.circleCenter center faceCenter = a :=
  UpperHalfPlane.circleCenter_eq_of_re_eq_zero (B := center) (s := 1)
    (by rw [UpperHalfPlane.coe_I]; apply Complex.ext <;> simp)
    faceCenter_re_pos.ne' (by rw [one_pow]; exact radius_sq) faceCenter_spec.2.1

private theorem edge_circle :
    Complex.normSq (((geodesicLine 1 (Real.log edgeHeight) : ℍ) : ℂ) - (0 : ℂ)) =
      edgeHeight ^ 2 ∧
      UpperHalfPlane.circleCenter (geodesicLine 1 (Real.log edgeHeight)) faceCenter = 0 :=
  UpperHalfPlane.circleCenter_eq_of_re_eq_zero
    (coe_geodesicLine_one_log edgeHeight_pos) faceCenter_re_pos.ne' (by ring)
    (by simpa using faceCenter_on_edgeCircle)

theorem angle_at_center :
    UpperHalfPlane.interiorAngle center edgeMidpoint faceCenter = Real.pi / 8 := by
  rw [edgeMidpoint_eq_geodesicLine,
    interiorAngle_I_geodesicLine_one log_height_pos faceCenter_re_pos, center_circle.2,
    center_circle.1, Real.sqrt_sq radius_pos.le, radius, div_inv_eq_mul,
    Bolza.R2EOctagonBelyiSide.Vertex.a_mul_s]
  exact Real.arccos_cos (by unfold theta; linarith [Real.pi_pos])
    (by unfold theta; linarith [Real.pi_pos])

theorem angle_at_faceCenter :
    UpperHalfPlane.interiorAngle faceCenter center edgeMidpoint = Real.pi / 3 := by
  rw [edgeMidpoint_eq_geodesicLine, interiorAngle_of_normal_form log_height_pos faceCenter_re_pos,
    center_circle.2, edge_circle.2, center_circle.1, Complex.ofReal_zero, edge_circle.1,
    Real.sqrt_sq radius_pos.le, Real.sqrt_sq edgeHeight_pos.le, sub_zero]
  exact faceCenter_spec.2.2.2

theorem angle_at_edgeMidpoint :
    UpperHalfPlane.interiorAngle edgeMidpoint faceCenter center = Real.pi / 2 := by
  rw [edgeMidpoint_eq_geodesicLine, interiorAngle_geodesicLine_one_I log_height_pos faceCenter_re_pos,
    edge_circle.2, zero_div, Real.arccos_zero]
  ring

/-- Finite vertices in counterclockwise order, of types 8, 3 and 2. -/
def chamber : CompactConvexPolygon 3 :=
  ⟨![center, faceCenter, edgeMidpoint], le_rfl, by
    obtain ⟨h₀, h₁, h₂⟩ := leftHalfPlane_normal_form one_lt_edgeHeight faceCenter_re_pos
    rw [← edgeMidpoint_eq_geodesicLine] at h₀ h₁ h₂
    intro i j hji hji'
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hji, absurd rfl hji', h₀, h₁, absurd rfl hji, absurd rfl hji',
      absurd rfl hji', h₂, absurd rfl hji]⟩

theorem chamber_angles :
    chamber.interiorAngle 0 = Real.pi / 8 ∧ chamber.interiorAngle 1 = Real.pi / 3 ∧
      chamber.interiorAngle 2 = Real.pi / 2 := by
  have hsub₀ : (0 : Fin 3) - 1 = 2 := rfl
  have hsub₁ : (1 : Fin 3) - 1 = 0 := rfl
  have hadd₁ : (1 : Fin 3) + 1 = 2 := rfl
  have hsub₂ : (2 : Fin 3) - 1 = 1 := rfl
  have hadd₂ : (2 : Fin 3) + 1 = 0 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [CompactConvexPolygon.interiorAngle_def, hsub₀, zero_add]
    exact angle_at_center
  · rw [CompactConvexPolygon.interiorAngle_def, hsub₁, hadd₁]
    exact angle_at_faceCenter
  · rw [CompactConvexPolygon.interiorAngle_def, hsub₂, hadd₂]
    exact angle_at_edgeMidpoint

end Bolza.SpectralTrace.BolzaTriangleGeometryChamber
