/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.ConvolutionLineTestHorocycle
import Bolza.SpectralTrace.ConvolutionLineTest
import Bolza.SpectralTrace.AbelHalfTestBeta
import Bolza.SpectralTrace.AbelHalfTestUpperL2

/-! Discharge the horocycle convolution hypotheses on the literal half-test. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.ConvolutionLineTestHalf

open MeasureTheory Set
open scoped UpperHalfPlane
open AbelInversionBasic (phi)
open AbelInversionTest (testQ pointPairArg pointPairArg_nonneg)
open AbelInversionPrimitive (phi_eq_zero_of_le)
open AbelTriangularHalfTest (triangular_eq_zero phi_eq_triangular_integral)
open ConvolutionLineTest (halfTest halfTest_bound lineTest)
open ConvolutionLineTestChart (pointPairArg_dist)
open ConvolutionLineTestHorocycle
open SigmaCapClassesProfile
open SphericalTransformData

private theorem halfPhi_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ phi (testQ halfTest) u := by
  by_cases h : u < pointPairArg halfRadius
  · rw [show halfTest = AbelTriangularHalfTest.triangular halfHeight halfRadius from rfl,
      phi_eq_triangular_integral radius_pos.le hu h]
    exact div_nonneg (integral_nonneg fun _ => div_nonneg
      (div_nonneg height_nonneg (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) Real.pi_pos.le
  · rw [phi_eq_zero_of_le (fun _ hv => AbelInversionTest.testQ_eq_zero_of_lt
        (fun _ hs => triangular_eq_zero hs) hv) (le_of_not_gt h)] <;> simp

private theorem halfProfile_cut_real {F : ℝ → ℝ}
    (hF : ∀ u, 0 ≤ u → F u = phi (testQ halfTest) u) (t : ℝ) (ht : halfRadius < t) :
    F (pointPairArg t) = 0 := by
  rw [hF _ (pointPairArg_nonneg _)]
  exact Complex.ofReal_eq_zero.mp (halfProfile_cut ht)

private theorem halfProfile_pair {F : ℝ → ℝ}
    (hF : ∀ u, 0 ≤ u → F u = phi (testQ halfTest) u) (z w : ℍ) :
    (F (pointPairArgument z w) : ℂ) = halfProfile (dist z w) := by
  rw [← pointPairArg_dist, hF _ (pointPairArg_nonneg _)] <;> rfl

private theorem half_rowLp {F : ℝ → ℝ}
    (hF : ∀ u, 0 ≤ u → F u = phi (testQ halfTest) u) :
    MemLp (fun z : ℍ => (F (pointPairArgument UpperHalfPlane.I z) : ℂ)) 2 volume := by
  have hrow : (fun z : ℍ => (F (pointPairArgument UpperHalfPlane.I z) : ℂ)) =
      fun z : ℍ => halfProfile (dist z UpperHalfPlane.I) := by
    funext z
    exact (halfProfile_pair hF UpperHalfPlane.I z).trans
      (congrArg halfProfile (dist_comm UpperHalfPlane.I z))
  rw [hrow]
  exact AbelHalfTestUpperL2.memLp_at_I height_nonneg radius_pos

private theorem half_line_ae {F : ℝ → ℝ} (hF : ∀ u, 0 ≤ u → F u = phi (testQ halfTest) u) :
    g F =ᵐ[(volume : Measure ℝ)] halfTest := by
  filter_upwards [AbelHalfTestBeta.integral_horocycle_ae height_nonneg radius_pos.le] with t ht
  calc
    g F t = ∫ x : ℝ, phi (testQ halfTest) (x ^ 2 + pointPairArg t) := by
      unfold g
      apply integral_congr_ae
      exact ae_of_all _ fun x => hF (x ^ 2 + pointPairArg t)
        (add_nonneg (sq_nonneg _) (pointPairArg_nonneg _))
    _ = halfTest t := ht

private theorem half_line_norm {F : ℝ → ℝ} (hF : ∀ u, 0 ≤ u → F u = phi (testQ halfTest) u) :
    g (fun a => |F a|) = g F := by
  funext t
  unfold g
  apply integral_congr_ae
  filter_upwards with x
  have hx : 0 ≤ abelArgument x t := add_nonneg (sq_nonneg _) (pointPairArg_nonneg t)
  rw [abs_of_nonneg (by rw [hF _ hx]; exact halfPhi_nonneg hx)]

theorem horocycle_k₂ (s : ℝ) :
    horocycleTransform (TheoryFirst.CompactConvolution.convolution volume
      halfProfile UpperHalfPlane.I) s = (lineTest s : ℂ) := by
  obtain ⟨F, hFm, hF⟩ := AbelHalfTestRadialL2.exists_measurable_phi
    (c := halfHeight) radius_pos.le
  have hline := half_line_ae hF
  have hB : ∀ᵐ t : ℝ ∂volume, g (fun a => |F a|) t ≤ halfHeight * halfRadius := by
    rw [half_line_norm hF]
    filter_upwards [hline] with t ht
    rw [ht]
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using halfTest_bound t)
  have hconv : hyperbolicConvolution F F =
      TheoryFirst.CompactConvolution.convolution volume halfProfile UpperHalfPlane.I := by
    funext w
    simp only [hyperbolicConvolution, TheoryFirst.CompactConvolution.convolution,
      radialKernel, halfProfile_pair hF]
  rw [← hconv, horocycle_convolution hFm hFm (halfProfile_cut_real hF) (halfProfile_cut_real hF)
    (half_rowLp hF) (half_rowLp hF) hB]
  apply congrArg Complex.ofReal
  unfold lineTest
  apply integral_congr_ae
  filter_upwards [hline,
    (quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure ℝ) s).ae hline] with t h₁ h₂
  change g F t = halfTest t at h₁
  change g F (s-t) = halfTest (s-t) at h₂
  rw [h₁, h₂]

end Bolza.SpectralTrace.ConvolutionLineTestHalf
