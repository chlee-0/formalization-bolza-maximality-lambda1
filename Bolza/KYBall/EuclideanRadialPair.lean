/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EigenfunctionMultiplierPolarDeriv

/-! The pointwise Dirichlet pairing with a radial test in a
Euclidean coordinate disk. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.EuclideanRadialPair

open Complex

def pairing (F T : ℂ → ℝ) (u : ℂ) : ℝ :=
  fderiv ℝ F u 1 * fderiv ℝ T u 1 + fderiv ℝ F u I * fderiv ℝ T u I

private theorem normSq_hasFDerivAt (u : ℂ) :
    HasFDerivAt (fun w : ℂ => normSq w) ((u.re • reCLM + u.re • reCLM) +
      (u.im • imCLM + u.im • imCLM)) u := by
  have hr : HasFDerivAt (fun w : ℂ => w.re) reCLM u := reCLM.hasFDerivAt
  have hi : HasFDerivAt (fun w : ℂ => w.im) imCLM u := imCLM.hasFDerivAt
  simpa only [normSq_apply] using (hr.fun_mul hr).fun_add (hi.fun_mul hi)

/-- A function of squared radius only tests the radial part of the
derivative of the first function. The coordinate pairing uses the
orthonormal real basis (1,i) of the Euclidean disk. -/
theorem pairing_normSq (F : ℂ → ℝ) {T : ℝ → ℝ} {u : ℂ} {d : ℝ}
    (hT : HasDerivAt T d (normSq u)) :
    pairing F (T ∘ normSq) u = 2 * d * fderiv ℝ F u u := by
  have htest := (hT.comp_hasFDerivAt u (normSq_hasFDerivAt u)).fderiv
  have hdecomp : u = u.re • (1 : ℂ) + u.im • I := by
    simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im u).symm
  have hlin : fderiv ℝ F u u =
      u.re * fderiv ℝ F u 1 + u.im * fderiv ℝ F u I := by
    calc
      _ = (fderiv ℝ F u) (u.re • (1 : ℂ) + u.im • I) := congrArg (fderiv ℝ F u) hdecomp
      _ = _ := by simp only [map_add, map_smul, smul_eq_mul]
  rw [pairing, htest, hlin]
  simp only [add_apply, smul_apply, reCLM_apply, imCLM_apply, one_re, one_im,
    I_re, I_im, smul_eq_mul]
  ring

/-- Along a polar ray the pairing with the squared-radius test is
its radial scalar factor times the radial derivative. -/
theorem pairing_circleMap {F : ℂ → ℝ} {T : ℝ → ℝ} {t θ d : ℝ}
    (hF : DifferentiableAt ℝ F (circleMap 0 t θ))
    (hT : HasDerivAt T d (t ^ 2)) :
    pairing F (T ∘ normSq) (circleMap 0 t θ) =
      2 * d * t * deriv (fun s => F (circleMap 0 s θ)) t := by
  have hnorm : normSq (circleMap 0 t θ) = t ^ 2 := by
    rw [normSq_eq_norm_sq, norm_circleMap_zero, sq_abs]
  have htest : HasDerivAt T d (normSq (circleMap 0 t θ)) := hnorm.symm ▸ hT
  have hpos : circleMap 0 t θ = t • exp (θ * I) := by
    simp only [circleMap_zero, Complex.real_smul]
  have hder : deriv (fun s => F (circleMap 0 s θ)) t =
      fderiv ℝ F (circleMap 0 t θ) (exp (θ * I)) :=
    (hF.hasFDerivAt.comp_hasDerivAt t
    (TauCeti.hasDerivAt_circleMap_radius 0 t θ)).deriv
  rw [pairing_normSq F htest, hder]
  have he : fderiv ℝ F (circleMap 0 t θ) (circleMap 0 t θ) =
      t * fderiv ℝ F (circleMap 0 t θ) (exp (θ * I)) := by
    calc
      _ = (fderiv ℝ F (circleMap 0 t θ)) (t • exp (θ * I)) :=
        congrArg (fderiv ℝ F (circleMap 0 t θ)) hpos
      _ = _ := by simp only [map_smul, smul_eq_mul]
  rw [he]
  ring

end Bolza.KYBall.EuclideanRadialPair

#print axioms Bolza.KYBall.EuclideanRadialPair.pairing_normSq
#print axioms Bolza.KYBall.EuclideanRadialPair.pairing_circleMap
