/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.BolzaTriangleGeometryChamber
public import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.Triangle.Group
import Bolza.R2EOctagonBelyiSide.Vertex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo

/-!
Identify the chamber mirrors by their two finite endpoints. The actual matrix
motions are their products with the imaginary-axis reflection.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.BolzaTriangleGeometryMirrors

open scoped UpperHalfPlane MatrixGroups
open Bolza.R2AOctagonGenerators.MatrixBase (R a theta coe_rotation rotation_inv)
open Bolza.R2AOctagonGenerators.MatrixRelations (project)
open Bolza.R2EOctagonBelyiSide.Points (center vertical)
open Bolza.SpectralTrace.BolzaTriangleGeometryBase
open Bolza.SpectralTrace.BolzaTriangleGeometryChamber
open TauCeti.UpperHalfPlane

abbrev polygon : ConvexPolygon 3 := chamber.toConvexPolygon

private theorem smul_eq_of_cross (M : SL(2, ℝ)) (w z : ℍ)
    (h : (M 0 0 : ℂ) * (w : ℂ) + (M 0 1 : ℂ) =
      (z : ℂ) * ((M 1 0 : ℂ) * (w : ℂ) + (M 1 1 : ℂ))) : M • w = z := by
  apply UpperHalfPlane.coe_injective
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self_apply]
  exact (div_eq_iff (UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ M) w)).mpr h

private theorem edge_circle_fixed (z : ℍ) (hz : Complex.normSq (z : ℂ) = edgeHeight ^ 2) :
    edgeHalfTurn • imaginaryAxisReflection z = z := by
  rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at hz
  apply smul_eq_of_cross
  apply Complex.ext <;> simp only [coe_edgeHalfTurn, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, imaginaryAxisReflection_re,
    imaginaryAxisReflection_im]
  · linear_combination inverseEdgeHeight * hz + edgeHeight * edgeHeight_mul_inverse
  · ring

private theorem vertex_circle_fixed (z : ℍ)
    (hz : Complex.normSq ((z : ℂ) - (a : ℂ)) = a ^ 2 + 1) :
    R⁻¹ • imaginaryAxisReflection z = z := by
  have hM : (↑(R⁻¹) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.cos theta, -Real.sin theta; Real.sin theta, Real.cos theta] := by
    rw [R, rotation_inv, coe_rotation, Real.cos_neg, Real.sin_neg, neg_neg]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at hz
  apply smul_eq_of_cross
  apply Complex.ext <;> simp only [hM, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, imaginaryAxisReflection_re,
    imaginaryAxisReflection_im]
  · linear_combination Real.sin theta * hz +
      2 * z.re * Bolza.R2EOctagonBelyiSide.Vertex.a_mul_s
  · ring

private theorem side_path (i : Fin 3) :
    IsGeodesicFromTo (polygon.sideGeodesic i)
      (.inl (chamber.vertex i)) (.inl (chamber.vertex (i + 1))) := by
  simpa only [CompactConvexPolygon.vertex_toConvexPolygon] using
    polygon.isGeodesicFromTo_sideGeodesic i

private theorem comp_axis_eq_of_two_points {g : PSL(2, ℝ)} {z w : ℍ}
    (h : IsGeodesicFromTo g (.inl z) (.inl w)) (M : SL(2, ℝ))
    (hz : M • imaginaryAxisReflection z = z) (hw : M • imaginaryAxisReflection w = w) :
    geodesicReflectionComp g 1 = project M := by
  have hez : geodesicReflectionComp g 1 • imaginaryAxisReflection z = z := by
    rw [geodesicReflectionComp_smul, geodesicReflection_one,
      imaginaryAxisReflection_imaginaryAxisReflection,
      (geodesicReflection_apply_eq_self_iff g z).mpr h.left_mem_range]
  have hew : geodesicReflectionComp g 1 • imaginaryAxisReflection w = w := by
    rw [geodesicReflectionComp_smul, geodesicReflection_one,
      imaginaryAxisReflection_imaginaryAxisReflection,
      (geodesicReflection_apply_eq_self_iff g w).mpr h.right_mem_range]
  have hpz : project M • imaginaryAxisReflection z = z :=
    (UpperHalfPlane.pslMk_smul M _).trans hz
  have hpw : project M • imaginaryAxisReflection w = w :=
    (UpperHalfPlane.pslMk_smul M _).trans hw
  symm
  apply eq_of_inv_mul_eq_one
  apply Matrix.ProjectiveSpecialLinearGroup.eq_one_of_smul_eq_self_of_smul_eq_self
    (z := imaginaryAxisReflection z) (w := imaginaryAxisReflection w)
  · rw [mul_smul, hez.trans hpz.symm, inv_smul_smul]
  · rw [mul_smul, hew.trans hpw.symm, inv_smul_smul]
  · exact imaginaryAxisReflection.injective.ne (fun e => h.ne (congrArg Sum.inl e.symm))

theorem oblique_mirror_comp_axis :
    geodesicReflectionComp (polygon.sideGeodesic 0) 1 = project R⁻¹ := by
  have hp : IsGeodesicFromTo (polygon.sideGeodesic 0) (.inl center) (.inl faceCenter) :=
    side_path 0
  apply comp_axis_eq_of_two_points hp
  · apply vertex_circle_fixed
    rw [UpperHalfPlane.coe_I]
    simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] <;> ring
  · exact vertex_circle_fixed _ faceCenter_on_vertexCircle

theorem circular_mirror_comp_axis :
    geodesicReflectionComp (polygon.sideGeodesic 1) 1 = project edgeHalfTurn := by
  have hp : IsGeodesicFromTo (polygon.sideGeodesic 1) (.inl faceCenter) (.inl edgeMidpoint) :=
    side_path 1
  apply comp_axis_eq_of_two_points hp
  · exact edge_circle_fixed _ faceCenter_on_edgeCircle
  · apply edge_circle_fixed
    change Complex.normSq ((edgeHeight : ℂ) * Complex.I) = edgeHeight ^ 2
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring

theorem vertical_mirror_comp_axis :
    geodesicReflectionComp (polygon.sideGeodesic 2) 1 = 1 := by
  have hp : IsGeodesicFromTo (polygon.sideGeodesic 2) (.inl edgeMidpoint) (.inl center) :=
    side_path 2
  rw [← map_one project]
  apply comp_axis_eq_of_two_points hp <;> rw [one_smul, imaginaryAxisReflection_apply_eq_self_iff]
  · change (((edgeHeight : ℂ) * Complex.I) : ℂ).re = 0
    simp [Complex.mul_re]
  · exact UpperHalfPlane.I_re

private theorem comp_via_axis (g h : PSL(2, ℝ)) :
    geodesicReflectionComp g h =
      geodesicReflectionComp g 1 * (geodesicReflectionComp h 1)⁻¹ := by
  rw [geodesicReflectionComp_inv, geodesicReflectionComp_mul_geodesicReflectionComp]

/-- The vertex product reverses the sign convention of the pinned center rotation. -/
theorem vertex_rotation : polygon.vertexReflectionComp 0 = (project R)⁻¹ := by
  rw [ConvexPolygon.vertexReflectionComp_zero, comp_via_axis, oblique_mirror_comp_axis,
    vertical_mirror_comp_axis, inv_one, mul_one, map_inv]

theorem face_rotation : polygon.vertexReflectionComp 1 = project (edgeHalfTurn * R) := by
  rw [ConvexPolygon.vertexReflectionComp_one, comp_via_axis, circular_mirror_comp_axis,
    oblique_mirror_comp_axis, map_inv, inv_inv, map_mul]

theorem face_rotation_fixes_faceCenter : polygon.vertexReflectionComp 1 • faceCenter = faceCenter := by
  have h₀ : IsGeodesicFromTo (polygon.sideGeodesic 0) (.inl center) (.inl faceCenter) :=
    side_path 0
  have h₁ : IsGeodesicFromTo (polygon.sideGeodesic 1) (.inl faceCenter) (.inl edgeMidpoint) :=
    side_path 1
  have hfix₀ := (geodesicReflection_apply_eq_self_iff (polygon.sideGeodesic 0) faceCenter).mpr
    h₀.right_mem_range
  have hfix₁ := (geodesicReflection_apply_eq_self_iff (polygon.sideGeodesic 1) faceCenter).mpr
    h₁.left_mem_range
  rw [ConvexPolygon.vertexReflectionComp_one, geodesicReflectionComp_smul, hfix₀, hfix₁]

theorem edge_rotation : polygon.vertexReflectionComp 2 = project edgeHalfTurn := by
  have hneg : project (-1 : SL(2, ℝ)) = 1 := by
    apply (QuotientGroup.eq_one_iff (N := Subgroup.center (SL(2, ℝ))) (-1)).mpr
    rw [Subgroup.mem_center_iff]
    intro g
    rw [neg_mul, mul_neg, one_mul, mul_one]
  have hpow : project edgeHalfTurn * project edgeHalfTurn = 1 := by
    rw [← map_mul, ← pow_two, edgeHalfTurn_sq, hneg]
  rw [ConvexPolygon.vertexReflectionComp_two, comp_via_axis, vertical_mirror_comp_axis,
    circular_mirror_comp_axis, one_mul, ← eq_inv_of_mul_eq_one_right hpow]

end Bolza.SpectralTrace.BolzaTriangleGeometryMirrors
