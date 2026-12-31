/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionFrames
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionHalfFermi
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionSewing
import Bolza.ThinPartFermi

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionFermiFrame

open Complex
open PaperSkeleton.Theta (Point)
open ThinPartFermi (Plane coordinates differential differential_apply y y_positive)
open AC0070ThetaDistortionFrames (mirror shearMap)
open AC0070ThetaDistortionHalfFermi (outward_shear_entry)
open AC0070ThetaDistortionSewing (halfTwist)
open AC0070ThetaDistortionShear (shearCoefficient)
open scoped UpperHalfPlane ComplexConjugate

/-- In an oriented orthonormal coordinate the real direction is the
positive cuff tangent and the imaginary direction points inward. -/
def planeFrame (ell r : ℝ) (v : ℂ) : Plane :=
  (-v.im, v.re / (ell * Real.cosh r))

/-- Positive conformal factor from that frame to the upper half-plane. -/
def fermiScale (ell : ℝ) (p : Plane) : ℂ :=
  Complex.equivRealProdCLM.symm
    (y ell p * Real.tanh p.1, y ell p / Real.cosh p.1)

theorem fermiScale_ne (ell : ℝ) (p : Plane) : fermiScale ell p ≠ 0 := by
  intro h
  have hIm : (fermiScale ell p).im = 0 := by rw [h, Complex.zero_im]
  change y ell p / Real.cosh p.1 = 0 at hIm
  exact (div_pos (y_positive ell p) (Real.cosh_pos _)).ne' hIm

/-- The checked native Fermi Jacobian in this frame is complex
multiplication. Its real and imaginary components are the two unit
directions multiplied by the native height. -/
theorem differential_planeFrame (ell : ℝ) (hell : ell ≠ 0) (p : Plane) (v : ℂ) :
    Complex.equivRealProdCLM.symm (differential ell p (planeFrame ell p.1 v)) =
      fermiScale ell p * v := by
  rw [differential_apply]
  apply Complex.ext
  · change y ell p / Real.cosh p.1 * (-v.im) +
        ell * y ell p * Real.sinh p.1 * (v.re / (ell * Real.cosh p.1)) =
      y ell p * Real.tanh p.1 * v.re - (y ell p / Real.cosh p.1) * v.im
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hell, (Real.cosh_pos p.1).ne'] <;> ring
  · change -y ell p * Real.tanh p.1 * (-v.im) +
        ell * y ell p * (v.re / (ell * Real.cosh p.1)) =
      y ell p * Real.tanh p.1 * v.im + (y ell p / Real.cosh p.1) * v.re
    field_simp [hell, (Real.cosh_pos p.1).ne'] <;> ring

/-- The local twist formula on real representatives of the period-one coordinate. -/
def liftedShear (ell w a : ℝ) (q : Plane) : Plane :=
  (q.1, q.2 + TwistHalfBand.halfShift w a q.1 / ell)

/-- Its derivative on the real Fermi plane. -/
def liftedShearDifferential (d : ℝ) : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ + d • ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem halfTwist_hasFDerivAt (ell : ℝ) (p : Point) (i : Fin 3) (q : Plane) :
    HasFDerivAt (liftedShear ell (9 / 16) (halfTwist p i))
      (liftedShearDifferential ((-shearCoefficient p i / Real.cosh q.1) / ell)) q := by
  have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := q)
  have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := q)
  have h₃ : HasDerivAt (TwistHalfBand.halfShift (9 / 16) (halfTwist p i))
      (-shearCoefficient p i / Real.cosh q.1) q.1 :=
    outward_shear_entry p i q.1
  exact h₁.prodMk (h₂.add ((h₃.div_const ell).comp_hasFDerivAt q h₁))

/-- The actual fitted coefficient is the upper-right entry when radial
vectors are expressed in the inward orientation. -/
theorem halfTwist_differential_in_frame (ell : ℝ) (hell : ell ≠ 0)
    (p : Point) (i : Fin 3) (q : Plane) (v : ℂ) :
    liftedShearDifferential ((-shearCoefficient p i / Real.cosh q.1) / ell)
      (planeFrame ell q.1 v) = planeFrame ell q.1 (shearMap (shearCoefficient p i) v) := by
  have hv : shearMap (shearCoefficient p i) v = v + ((shearCoefficient p i * v.im : ℝ) : ℂ) := by
    simp [shearMap, Complex.real_smul]
  apply Prod.ext
  · change -v.im = -(shearMap (shearCoefficient p i) v).im
    rw [hv, Complex.add_im, Complex.ofReal_im, add_zero]
  · change v.re / (ell * Real.cosh q.1) +
      ((-shearCoefficient p i / Real.cosh q.1) / ell) * (-v.im) =
      (shearMap (shearCoefficient p i) v).re / (ell * Real.cosh q.1)
    rw [hv, Complex.add_re, Complex.ofReal_re]
    field_simp [hell, (Real.cosh_pos q.1).ne'] <;> ring

/-- The physical shear read in the upper half-plane after the two Fermi
coordinates are applied. This is the local derivative used by the lift
once its projected chart formula has been identified. -/
theorem composed_fermi_shear_derivative (ell : ℝ) (hell : ell ≠ 0)
    (p : Point) (i : Fin 3) (q : Plane) (v : ℂ) :
    let F := liftedShear ell (9 / 16) (halfTwist p i)
    Complex.equivRealProdCLM.symm
        (fderiv ℝ (coordinates ell ∘ F) q (planeFrame ell q.1 v)) =
      fermiScale ell (F q) * shearMap (shearCoefficient p i) v := by
  dsimp only
  let F := liftedShear ell (9 / 16) (halfTwist p i)
  have hD := ((ThinPartFermi.coordinates_hasFDerivAt ell (F q)).comp q
    (halfTwist_hasFDerivAt ell p i q)).fderiv
  change Complex.equivRealProdCLM.symm (fderiv ℝ (coordinates ell ∘ F) q
    (planeFrame ell q.1 v)) = _
  rw [hD, ContinuousLinearMap.comp_apply, halfTwist_differential_in_frame ell hell]
  exact differential_planeFrame ell hell (F q) _

/-- Reflection across the perpendicular at the indicated period-one phase. -/
def reflectedCoordinates (t : ℝ) (q : Plane) : Plane :=
  (q.1, 2 * t - q.2)

/-- The normalized derivative of the perpendicular reflection is the
same tangential sign change used by the reflected length estimate. -/
theorem reflection_in_frame (ell t : ℝ) (hell : ell ≠ 0) (q : Plane) (v : ℂ) :
    Complex.equivRealProdCLM.symm
        (fderiv ℝ (coordinates ell ∘ reflectedCoordinates t) q (planeFrame ell q.1 v)) =
      fermiScale ell (reflectedCoordinates t q) * mirror v := by
  let N : Plane →L[ℝ] Plane := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (-(ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hN : HasFDerivAt (reflectedCoordinates t) N q :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).const_sub (2 * t))
  have h := ((ThinPartFermi.coordinates_hasFDerivAt ell (reflectedCoordinates t q)).comp
    q hN).fderiv
  have hFrame : N (planeFrame ell q.1 v) =
      planeFrame ell (reflectedCoordinates t q).1 (mirror v) := by
    change (-v.im, -(v.re / (ell * Real.cosh q.1))) =
      (-(-conj v).im, (-conj v).re / (ell * Real.cosh q.1))
    simp only [Complex.neg_im, Complex.conj_im, neg_neg, Complex.neg_re,
      Complex.conj_re, neg_div]
  rw [h, ContinuousLinearMap.comp_apply, hFrame]
  exact differential_planeFrame ell hell (reflectedCoordinates t q) (mirror v)

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionFermiFrame
