/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedClosedChamber
import Bolza.SpectralTrace.BolzaTriangleGeometryChamber

/-! The order-two vertex of the finer native chamber has affine
branch coordinate `√2 - 1` for the fixed center and midpoint marks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KYNativeZMidpointMark

open Set GluedCurve
open scoped UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open R2EOctagonBelyiSide.Points (vertical)
open R2EOctagonBelyiSide.SectorReflection (mirror)
open SpectralTrace.BolzaTriangleGeometryBase (edgeMidpoint edgeHeight edgeHeight_sq)
open SpectralTrace.BolzaTriangleGeometryChamber (chamber)
open OctagonTriangleInteriors (reflectedRegion)
open NativeMarkedClosedChamber (CenterMark MidpointMark sphericalChamber
  closure_reflectedRegion_eq coordinates_faces coordinates_image_closed)
open OctagonMarkedInterior (point)
open ThinPartCoordinateChambers (radiusSq)

theorem midpoint_mem_closure : edgeMidpoint ∈ closure reflectedRegion := by
  rw [closure_reflectedRegion_eq]
  refine ⟨edgeMidpoint, ?_, ?_⟩
  · rw [chamber.carrier_toConvexPolygon]
    exact chamber.vertex_mem_carrier 2
  · apply UpperHalfPlane.ext_re_im <;> simp [mirror, edgeMidpoint, vertical]

/-- The two geometric wall equations and the unit sphere fix the
marked affine coordinate of the order-two vertex. -/
theorem branch_at_midpoint (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N))
    (hc : CenterMark F) (hm : MidpointMark F) :
    BranchProjection.branch (point G F edgeMidpoint) =
      (((Real.sqrt 2 - 1 : ℝ) : ℂ) : OnePoint ℂ) := by
  let p := point G F edgeMidpoint
  let x := SphereGeneratorAction.coordinates p
  have hx : x ∈ sphericalChamber := by
    rw [← coordinates_image_closed G F hc hm]
    exact ⟨edgeMidpoint, midpoint_mem_closure, rfl⟩
  have hRe : edgeMidpoint.re = 0 := by simp [edgeMidpoint, vertical, Complex.mul_re]
  have hNorm : Complex.normSq (edgeMidpoint : ℂ) = R2AOctagonGenerators.MatrixBase.u := by
    simpa [Complex.normSq_apply, edgeMidpoint, vertical, pow_two] using edgeHeight_sq
  have hy : x 2 = 0 := (coordinates_faces G F hc hm edgeMidpoint).1 hRe
  have hz : x 0 = x 1 := (coordinates_faces G F hc hm edgeMidpoint).2.2 hNorm
  have hRad : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    have h := hx.2
    simpa only [radiusSq, Fin.sum_univ_three] using h
  have hx₁ : 0 ≤ x 1 := hx.1.1 1
  have hTwo : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hPos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hRef : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, hTwo]
    norm_num
  have hxSq : x 1 ^ 2 = (1 / Real.sqrt 2 : ℝ) ^ 2 := by
    rw [hz, hy] at hRad
    nlinarith
  have hxVal : x 1 = 1 / Real.sqrt 2 :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp hxSq).resolve_right (by
      intro h
      linarith [div_pos (show (0 : ℝ) < 1 by norm_num) hPos])
  let χ : ℝ := Real.sqrt 2 - 1
  have hDen : 0 < 1 + χ ^ 2 := by positivity
  have hNormχ : Complex.normSq (χ : ℂ) = χ ^ 2 := by
    simp [Complex.normSq_apply, pow_two]
  have hX : BranchTrial.sphereX (χ : ℂ) = 1 / Real.sqrt 2 := by
    simp only [BranchTrial.sphereX, Complex.ofReal_re, hNormχ]
    apply (div_eq_div_iff hDen.ne' hPos.ne').mpr
    unfold χ
    linear_combination hTwo
  have hZ : BranchTrial.sphereZ (χ : ℂ) = 1 / Real.sqrt 2 := by
    simp only [BranchTrial.sphereZ, hNormχ]
    apply (div_eq_div_iff hDen.ne' hPos.ne').mpr
    unfold χ
    linear_combination -(Real.sqrt 2 - 1) * hTwo
  have hY : BranchTrial.sphereY (χ : ℂ) = 0 := by
    simp [BranchTrial.sphereY]
  change BranchProjection.branch p = ((χ : ℂ) : OnePoint ℂ)
  apply SphereMarking.lineHomeomorph.injective
  change SphereMarking.surface p = SphereMarking.lineHomeomorph ((χ : ℂ) : OnePoint ℂ)
  apply Subtype.ext
  rw [SphereMarking.line_formula]
  ext i
  fin_cases i
  · exact hxVal.trans hX.symm
  · exact hy.trans hY.symm
  · exact (hz.trans hxVal).trans hZ.symm

end Bolza.KYBall.KYNativeZMidpointMark

#print axioms Bolza.KYBall.KYNativeZMidpointMark.midpoint_mem_closure
#print axioms Bolza.KYBall.KYNativeZMidpointMark.branch_at_midpoint
