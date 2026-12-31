/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.CayleyCoordinatePair
import Bolza.KYBall.CayleyRadialPair
import Bolza.KYBall.CayleyRadialTest
import Bolza.KYBall.HyperbolicAnnularEnergy

/-! Integrate the classical hyperbolic pairing of a C¹ function
with the literal annular cutoff, using Cayley polar coordinates. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.CayleyAnnularFlux

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped ContDiff UpperHalfPlane
open ThinPartCayleySchwarz (fromDisk fromDisk_ofComplex inverseExpr inverseExpr_pos)
open RadialCoordinates (diskRadius circleMean abs_radius_lt_one radius_pos)
open HyperbolicRadialRayAverage (ray)
open SpectralTrace.EigenfunctionMultiplierDisk (upperCoordinates)
open WeakRadialCutoff (cutoff)
open CayleyRadialTest (squareProfile)
open EuclideanRadialPair (pairing)

private theorem continuous_energy {F T : ℂ → ℝ}
    (hF : ContDiffOn ℝ 1 F UpperHalfPlane.upperHalfPlaneSet)
    (hT : ContDiffOn ℝ 1 T UpperHalfPlane.upperHalfPlaneSet) :
    Continuous (fun w : ℍ => w.im ^ 2 * pairing F T (w : ℂ)) := by
  have hf : Continuous (fun w : ℍ => fderiv ℝ F (w : ℂ)) :=
    (hF.continuousOn_fderiv_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet le_rfl).comp_continuous
      UpperHalfPlane.continuous_coe (fun w => w.im_pos)
  have ht : Continuous (fun w : ℍ => fderiv ℝ T (w : ℂ)) :=
    (hT.continuousOn_fderiv_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet le_rfl).comp_continuous
      UpperHalfPlane.continuous_coe (fun w => w.im_pos)
  exact (UpperHalfPlane.continuous_im.pow 2).mul
    (((hf.clm_apply continuous_const).mul (ht.clm_apply continuous_const)).add
      ((hf.clm_apply continuous_const).mul (ht.clm_apply continuous_const)))

/-- Transport the classical energy of a supported test to a conformal disk.
The factor from the Cayley derivative cancels the change of area. -/
theorem integral_eq_disk_pairing (z : ℍ) (r : ℝ) {F T : ℂ → ℝ}
    (hF : ContDiffOn ℝ 1 F UpperHalfPlane.upperHalfPlaneSet)
    (hT : ContDiffOn ℝ 1 T UpperHalfPlane.upperHalfPlaneSet) :
    (∫ w in ball z r, w.im ^ 2 * pairing F T (w : ℂ)) =
      ∫ u in ball (0 : ℂ) (diskRadius r), pairing (F ∘ inverseExpr z) (T ∘ inverseExpr z) u := by
  rw [HyperbolicPolarIntegral.integral_cayley z r
    (HyperbolicPolarIntegral.integrable_closedDisk (continuous_energy hF hT) z r)]
  apply setIntegral_congr_fun measurableSet_ball
  intro u hu
  have hu' : ‖u‖ < 1 :=
    (mem_ball_zero_iff.mp hu).trans (Real.tanh_lt_one (r / 2))
  have hy := inverseExpr_pos z u hu'
  have hf := (hF.contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hy)).differentiableAt
    one_ne_zero
  have ht := (hT.contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hy)).differentiableAt
    one_ne_zero
  rw [CayleyCoordinatePair.hyperbolic_pairing z hu' hf ht, ←
    ThinPartCayleySchwarz.fromDisk_coe z u hu']
  simp only [smul_eq_mul]

/-- A test that agrees with the cutoff throughout the unit disk
has the radial flux pairing with every C¹ scalar there. -/
theorem integral_eq_flux (z : ℍ) {f t : ℍ → ℝ}
    (hf : ContDiffOn ℝ 1 (f ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet)
    (ht : ContDiffOn ℝ 1 (t ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (hend : r + ε < 1)
    (htest : ∀ w ∈ ball z 1, t w = cutoff r ε (dist w z)) :
    (∫ w in ball z 1, w.im ^ 2 * pairing (f ∘ UpperHalfPlane.ofComplex)
        (t ∘ UpperHalfPlane.ofComplex) (w : ℂ)) =
      ∫ s in r..r + ε, (2 * π * Real.sinh s * deriv (circleMean z f) s) *
        deriv (cutoff r ε) s := by
  let F := f ∘ UpperHalfPlane.ofComplex
  let T := t ∘ UpperHalfPlane.ofComplex
  let q := squareProfile r ε
  have hfc : ContDiffOn ℝ 1 (upperCoordinates (fun w => (f w : ℂ)))
      UpperHalfPlane.upperHalfPlaneSet := Complex.ofRealCLM.contDiff.comp_contDiffOn hf
  apply HyperbolicAnnularEnergy.integral_eq_annular_flux z hfc (continuous_energy hf ht)
    hr.le hε hend.le
  intro s hs θ
  let u : ℂ := circleMap 0 (diskRadius s) θ
  have huabs : ‖u‖ < 1 := by
    simpa only [u, norm_circleMap_zero] using abs_radius_lt_one s
  have hu : u ∈ ball (0 : ℂ) (diskRadius 1) := by
    rw [mem_ball_zero_iff, show ‖u‖ = diskRadius s by
      simp only [u, norm_circleMap_zero, abs_of_pos (radius_pos hs.1)]]
    exact (WPDiskEmbedding.tanh_lt_tanh_iff (s / 2) (1 / 2)).mpr (by linarith [hs.2])
  have hy : inverseExpr z u ∈ UpperHalfPlane.upperHalfPlaneSet := inverseExpr_pos z u huabs
  have hF := (hf.contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hy)).differentiableAt
    one_ne_zero
  have hT := (ht.contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hy)).differentiableAt
    one_ne_zero
  have hQ : DifferentiableAt ℝ q (diskRadius s ^ 2) :=
    (CayleyRadialTest.squareProfile_contDiffAt hr hε
      (by
        simpa only [one_pow] using (sq_lt_sq₀ (radius_pos hs.1).le zero_le_one).mpr
          ((le_abs_self _).trans_lt (abs_radius_lt_one s)))
      (n := 1)).differentiableAt one_ne_zero
  have htestGerm : (T ∘ inverseExpr z) =ᶠ[𝓝 u] (q ∘ normSq) := by
    filter_upwards [isOpen_ball.mem_nhds hu] with x hx
    have hx' := (mem_ball_zero_iff.mp hx).trans (Real.tanh_lt_one (1 / 2))
    change t (UpperHalfPlane.ofComplex (inverseExpr z x)) = squareProfile r ε (normSq x)
    rw [← fromDisk_ofComplex z x hx', CayleyRadialTest.squareProfile_fromDisk z hx']
    exact htest _ ((WPDiskEmbedding.fromDisk_ball_iff z x hx' 1).mpr
      (mem_ball_zero_iff.mp hx))
  have hRay (a : ℝ) : F (inverseExpr z (circleMap 0 (diskRadius a) θ)) =
      f (ray z θ a) := by
    have ha : ‖circleMap (0 : ℂ) (diskRadius a) θ‖ < 1 := by
      simpa only [norm_circleMap_zero] using abs_radius_lt_one a
    change f (UpperHalfPlane.ofComplex (inverseExpr z (circleMap 0 (diskRadius a) θ))) = _
    rw [← fromDisk_ofComplex z _ ha, ray]
  have hcoordinate := CayleyCoordinatePair.hyperbolic_pairing z huabs hF hT
  have hradial := CayleyRadialPair.pairing_cayley_radial hs.1
    (hF.comp u (WPDiskVolume.inverseExpr_hasDerivAt z u huabs).complexToReal_fderiv.differentiableAt)
    hQ (CayleyRadialTest.squareProfile_germ hs.1)
  have hchange : pairing (F ∘ inverseExpr z) (T ∘ inverseExpr z) u =
      pairing (F ∘ inverseExpr z) (q ∘ normSq) u := by
    unfold pairing
    rw [htestGerm.fderiv_eq]
  have hdensity : WPDiskMeanValue.density u ≠ 0 := by
    unfold WPDiskMeanValue.density
    apply div_ne_zero (by norm_num)
    exact pow_ne_zero 2 (by nlinarith [norm_nonneg u])
  apply mul_left_cancel₀ hdensity
  rw [← ThinPartCayleySchwarz.fromDisk_coe z u huabs] at hcoordinate
  change WPDiskMeanValue.density u *
      ((fromDisk z u).im ^ 2 * pairing F T ((fromDisk z u : ℍ) : ℂ)) = _
  calc
    _ = pairing (F ∘ inverseExpr z) (T ∘ inverseExpr z) u := hcoordinate.symm
    _ = pairing (F ∘ inverseExpr z) (q ∘ normSq) u := hchange
    _ = _ := by
      rw [← mul_assoc]
      exact hradial.trans (by
        change WPDiskMeanValue.density u *
            deriv (fun a => F (inverseExpr z (circleMap 0 (diskRadius a) θ))) s *
              deriv (cutoff r ε) s = _
        rw [funext hRay])

end Bolza.KYBall.CayleyAnnularFlux

#print axioms Bolza.KYBall.CayleyAnnularFlux.integral_eq_flux
#print axioms Bolza.KYBall.CayleyAnnularFlux.integral_eq_disk_pairing
