/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.AreaNormalizationDensity
import Bolza.KYBall.AreaNormalizationLaplacian
import Bolza.KYBall.AreaNormalizationReference

noncomputable section

namespace Bolza.KYBall.AreaNormalizationMember

open GluedCurve MeasureTheory WPNativeBolzaEvaluation NativeRegionTwoFamily
open AreaNormalizationDensity AreaNormalizationLaplacian

variable {G : Geometry} {x y : Fin 3 → ℝ} {hS : S_B}
  {hs : T3NativeAnalyticInputsBoundEq.bound x y < 1}

/-- Multiplication by the unscaled volume factor cancels the inverse. -/
theorem density_mul_laplacian (m : MemberCover G x y hS hs) (p : Space) :
    Surface.density m p * memberPhiLaplacian m p = 1 - Surface.density m p := by
  have h := congrArg (fun z : ℝ => z * (1 - Surface.w G x y p))
    (SurfaceCurvature.curvature_equation m p)
  change SurfaceCurvature.unscaledPhiLaplacian m p * (1 - Surface.w G x y p) =
    ((1 - Surface.w G x y p)⁻¹ - Real.exp (2 * m.phi p)) * (1 - Surface.w G x y p) at h
  rw [unscaled_laplacian_eq, sub_mul, inv_mul_cancel₀ (one_sub_w_pos (G := G) hS hs p).ne'] at h
  rw [density_factor]
  exact (mul_right_comm (Real.exp (2 * m.phi p)) (1 - Surface.w G x y p)
    (memberPhiLaplacian m p)).trans h

/-- Integrate curvature against one and transport through the actual area density. -/
theorem integral_density_eq_reference (m : MemberCover G x y hS hs) :
    (∫ p, Surface.density m p ∂BolzaSpectralInput.nativeVolume G) =
      ∫ _ : Space, (1 : ℝ) ∂BolzaSpectralInput.nativeVolume G := by
  letI := reference_finite G
  have h := LocalMaximalitySourceForms.integral_density
    (BolzaSpectralInput.nativeVolume G) (Surface.volume m) (Surface.density m)
    (density_measurable m) (density_pos m) (Surface.volume_eq_withDensity m) (memberPhiLaplacian m)
  rw [integral_member_laplacian_zero] at h
  have hz : (∫ p, 1 - Surface.density m p ∂BolzaSpectralInput.nativeVolume G) = 0 := by
    calc
      _ = ∫ p, Surface.density m p * memberPhiLaplacian m p
          ∂BolzaSpectralInput.nativeVolume G :=
        integral_congr_ae (ae_of_all _ fun p => (density_mul_laplacian m p).symm)
      _ = 0 := h.symm
  rw [integral_sub (integrable_const (1 : ℝ)) (density_integrable m)] at hz
  exact (sub_eq_zero.mp hz).symm

theorem member_area_of_reference (m : MemberCover G x y hS hs)
    (hArea : Reference.ReferenceArea G) : Surface.MemberArea m :=
  (integral_density_eq_reference m).trans hArea

/-- Every literal hyperbolic member has area four pi. -/
theorem member_area (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (m : MemberCover G x y hS hs) : Surface.MemberArea m :=
  member_area_of_reference m (AreaNormalizationReference.reference_area G A hS)

end Bolza.KYBall.AreaNormalizationMember
