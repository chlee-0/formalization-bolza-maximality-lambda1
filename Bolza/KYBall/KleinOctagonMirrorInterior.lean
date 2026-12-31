/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinOctagonMirrorBijection
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Semicircle

/-! The three open mirrors describe the interior of the arithmetic
(2,3,8) chamber. -/

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups

namespace Bolza.KYBall.KleinOctagonMirrorInterior

open TauCeti.UpperHalfPlane
open Bolza.KYBall.KleinOctagonMirrors (region)
open Bolza.R2AOctagonGenerators.MatrixBase (a)
open Bolza.R2EOctagonBelyiSide.Points (center vertical)
open Bolza.SpectralTrace.BolzaTriangleGeometryBase (edgeMidpoint edgeHeight one_lt_edgeHeight)
open Bolza.SpectralTrace.BolzaTriangleGeometryChamber

/-- The strict mirror inequalities cut out the interior of the actual
compact triangle from the arithmetic octagon. -/
theorem region_eq_interior :
    region = interior Bolza.SpectralTrace.BolzaTriangleGeometryChamber.chamber.carrier := by
  have vertex_re : 0 < faceCenter.re := faceCenter_re_pos
  have edge_re : edgeMidpoint.re = 0 := by
    simp [edgeMidpoint, vertical, Complex.mul_re, ← UpperHalfPlane.coe_re]
  have edge_im : edgeMidpoint.im = edgeHeight := by
    simp [edgeMidpoint, vertical, Complex.mul_im, ← UpperHalfPlane.coe_im]
  have center_lt_face : center.re < faceCenter.re := by simpa using vertex_re
  have edge_lt_face : edgeMidpoint.re < faceCenter.re := by simpa only [edge_re] using vertex_re
  have center_lt_edge : center.im < edgeMidpoint.im := by
    simpa only [edge_im, UpperHalfPlane.I_im] using one_lt_edgeHeight
  have center_ne_edge : center ≠ edgeMidpoint := fun h =>
    center_lt_edge.ne (congrArg UpperHalfPlane.im h)
  have cc : UpperHalfPlane.circleCenter center faceCenter = a := by
    have hs : (Real.sqrt (a ^ 2 + 1)) ^ 2 = a ^ 2 + 1 :=
      Real.sq_sqrt (by positivity)
    exact (UpperHalfPlane.circleCenter_eq_of_re_eq_zero
      (B := center) (s := 1) (UpperHalfPlane.coe_I.trans rfl)
      faceCenter_re_pos.ne' (by simpa only [one_pow] using hs)
      (faceCenter_on_vertexCircle.trans hs.symm)).2
  have ce : UpperHalfPlane.circleCenter edgeMidpoint faceCenter = 0 := by
    have hc : (edgeMidpoint : ℂ) = ⟨0, edgeHeight⟩ :=
      Complex.ext edge_re edge_im
    exact (UpperHalfPlane.circleCenter_eq_of_re_eq_zero hc
      faceCenter_re_pos.ne' (by ring) (by simpa using faceCenter_on_edgeCircle)).2
  have revHalf {z w : ℍ} (h : z ≠ w) :
      leftHalfPlane (geodesicBetween w z) = rightHalfPlane (geodesicBetween z w) := by
    rw [geodesicBetween_swap h, leftHalfPlane_mul_pslS, rightHalfPlane_mul_dilation]
  have side (i : Fin 3) : leftHalfPlane (chamber.toConvexPolygon.sideGeodesic i) =
      leftHalfPlane (geodesicBetween (chamber.vertex i) (chamber.vertex (i + 1))) := by
    rw [ConvexPolygon.sideGeodesic_def, CompactConvexPolygon.vertex_toConvexPolygon,
      CompactConvexPolygon.vertex_toConvexPolygon]
    apply leftHalfPlane_geodesicFromTo_inl_inl
    intro h
    apply chamber.toConvexPolygon.vertex_ne_vertex_add_one i
    simp only [CompactConvexPolygon.vertex_toConvexPolygon, h]
  ext z
  have h₀ : z ∈ leftHalfPlane (geodesicBetween center faceCenter) ↔
      2 * a * z.re < Complex.normSq (z : ℂ) - 1 := by
    rw [revHalf (ne_of_apply_ne UpperHalfPlane.re center_lt_face.ne.symm),
      mem_rightHalfPlane_geodesicBetween_iff_of_lt_re center_lt_face,
      UpperHalfPlane.circleCenter_comm, cc, faceCenter_on_vertexCircle]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      sub_zero, ← pow_two]
    constructor <;> intro h <;> nlinarith only [h]
  have h₁ : z ∈ leftHalfPlane (geodesicBetween faceCenter edgeMidpoint) ↔
      Complex.normSq (z : ℂ) < edgeHeight ^ 2 := by
    rw [revHalf (ne_of_apply_ne UpperHalfPlane.re edge_lt_face.ne),
      mem_rightHalfPlane_geodesicBetween_iff_of_re_lt edge_lt_face, ce,
      Complex.ofReal_zero, sub_zero, sub_zero]
    have hz : Complex.normSq (edgeMidpoint : ℂ) = edgeHeight ^ 2 := by
      rw [Complex.normSq_apply]
      change edgeMidpoint.re * edgeMidpoint.re + edgeMidpoint.im * edgeMidpoint.im = _
      rw [edge_re, edge_im]
      ring
    rw [hz]
  have h₂ : z ∈ leftHalfPlane (geodesicBetween edgeMidpoint center) ↔ 0 < z.re := by
    rw [revHalf center_ne_edge, mem_rightHalfPlane_geodesicBetween_iff_of_re_eq
      (by simp only [UpperHalfPlane.I_re, edge_re]) center_lt_edge, UpperHalfPlane.I_re]
  rw [← CompactConvexPolygon.carrier_toConvexPolygon, ConvexPolygon.mem_interior_carrier_iff]
  simp only [side, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  change (0 < z.re ∧ _ ∧ _) ↔
    (z ∈ leftHalfPlane (geodesicBetween center faceCenter) ∧
      z ∈ leftHalfPlane (geodesicBetween faceCenter edgeMidpoint) ∧
      z ∈ leftHalfPlane (geodesicBetween edgeMidpoint center))
  rw [h₀, h₁, h₂]
  tauto

/-- The actual arithmetic chamber has the open quadrature triangle as
its aligned Klein image. -/
theorem coordinates_bijOn_interior :
    Set.BijOn KleinOctagonMirrors.coordinates (interior chamber.carrier)
      KleinOctagonSquare.triangle := by
  rw [← region_eq_interior]
  exact KleinOctagonMirrorBijection.coordinates_bijOn

end Bolza.KYBall.KleinOctagonMirrorInterior

#print axioms Bolza.KYBall.KleinOctagonMirrorInterior.region_eq_interior
#print axioms Bolza.KYBall.KleinOctagonMirrorInterior.coordinates_bijOn_interior
