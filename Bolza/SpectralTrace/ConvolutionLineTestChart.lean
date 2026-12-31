/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SphericalTransformJacobian
import Bolza.SpectralTrace.SphericalTransformNormalization
import Bolza.SpectralTrace.AbelHalfTestUpperGeometry
import Bolza.ThinPartFermiVolume
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Complex.UpperHalfPlane.Measure

/-! Native volume and the horizontal affine substitution in the existing log chart. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.ConvolutionLineTestChart

open MeasureTheory Set
open scoped UpperHalfPlane
open SphericalTransformData SphericalTransformJacobian SphericalTransformNormalization
open AbelInversionTest (pointPairArg pointPairArg_eq_exp)

def horocycle (x s : ℝ) : ℍ :=
  ⟨⟨(logChart UpperHalfPlane.I (x,s)).1, (logChart UpperHalfPlane.I (x,s)).2⟩,
    by simpa [logChart] using Real.exp_pos s⟩

theorem horocycle_re (x s : ℝ) : (horocycle x s).re = x * Real.exp (s/2) := by
  simp [horocycle, logChart]

theorem horocycle_im (x s : ℝ) : (horocycle x s).im = Real.exp s := by
  simp [horocycle, logChart]

theorem exp_half_sq (s : ℝ) : Real.exp (s/2)^2 = Real.exp s := by
  rw [pow_two, ← Real.exp_add, show s/2+s/2 = s by ring]

theorem pointPairArg_dist (z w : ℍ) : pointPairArg (dist z w) = pointPairArgument z w := by
  rw [pointPairArg, UpperHalfPlane.cosh_dist']
  simp only [pointPairArgument, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  field_simp [z.im_ne_zero, w.im_ne_zero] <;> ring

private theorem pointPairArgument_coords (z w : ℍ) :
    pointPairArgument z w = ((w.re-z.re)^2 + (w.im-z.im)^2)/(z.im*w.im) := by
  simp only [pointPairArgument, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  congr 1
  ring

def shifted (z : ℍ) (s x : ℝ) : ℝ :=
  (x - z.re / Real.exp (s/2)) / Real.exp (Real.log z.im / 2)

theorem argument_horocycle (z : ℍ) (s x : ℝ) :
    pointPairArgument z (horocycle x s) = abelArgument (shifted z s x) (s-Real.log z.im) := by
  rw [pointPairArgument_coords, horocycle_re, horocycle_im]
  change _ = shifted z s x ^ 2 + pointPairArg (s-Real.log z.im)
  rw [shifted, div_pow, exp_half_sq, pointPairArg_eq_exp, Real.exp_sub,
    show -(s-Real.log z.im) = Real.log z.im-s by ring, Real.exp_sub, Real.exp_log z.im_pos]
  have h := exp_half_sq s
  rw [← h]
  field_simp [z.im_ne_zero, (Real.exp_pos (s/2)).ne'] <;> ring

theorem argument_at_I (x s : ℝ) :
    pointPairArgument UpperHalfPlane.I (horocycle x s) = abelArgument x s := by
  rw [argument_horocycle]
  simp [shifted]

theorem integral_shifted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E) (z : ℍ) (s : ℝ) :
    (∫ x, F (shifted z s x)) =
      Real.exp (Real.log z.im/2) • ∫ x, F x := by
  unfold shifted
  rw [integral_sub_right_eq_self (fun x : ℝ => F (x / Real.exp (Real.log z.im/2))),
    Measure.integral_comp_div, abs_of_pos (Real.exp_pos _)]

theorem integrable_shifted {E : Type*} [NormedAddCommGroup E] {F : ℝ → E}
    (hF : Integrable F) (z : ℍ) (s : ℝ) :
    Integrable (fun x => F (shifted z s x)) := by
  unfold shifted
  exact ((integrable_comp_div_iff F (Real.exp_pos (Real.log z.im/2)).ne').2 hF).comp_sub_right _

private theorem integral_coordinates (F : ℍ → ℂ) :
    (∫ w, F w) = ∫ q in {q : ℝ × ℝ | 0 < q.2}, (q.2^2)⁻¹ •
      F (UpperHalfPlane.ofComplex (Complex.mk q.1 q.2)) := by
  rw [UpperHalfPlane.integral_eq_setIntegral_inv_im_sq_smul]
  have he := Complex.volume_preserving_equiv_real_prod.setIntegral_image_emb
    Complex.measurableEquivRealProd.measurableEmbedding
    (fun q => (q.2^2)⁻¹ • F (UpperHalfPlane.ofComplex (Complex.mk q.1 q.2)))
    UpperHalfPlane.upperHalfPlaneSet
  have himage : Complex.measurableEquivRealProd '' UpperHalfPlane.upperHalfPlaneSet =
      {q : ℝ × ℝ | 0 < q.2} := by
    rw [← UpperHalfPlane.range_coe, ThinPartFermiVolume.real_image_upper]
  rw [himage] at he
  refine (setIntegral_congr_fun UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet ?_).trans he.symm
  intro w _
  rfl

theorem integral_horocycle_chart (F : ℍ → ℂ) :
    (∫ z, F z) = ∫ p : ℝ × ℝ, (Real.exp (p.2/2))⁻¹ • F (horocycle p.1 p.2) := by
  rw [integral_coordinates, integral_logChart UpperHalfPlane.I]
  apply integral_congr_ae
  filter_upwards with p
  have hpoint : UpperHalfPlane.ofComplex (Complex.mk (logChart UpperHalfPlane.I p).1
      (logChart UpperHalfPlane.I p).2) = horocycle p.1 p.2 := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa [logChart] using Real.exp_pos p.2)]
    rfl
  rw [hpoint, smul_smul]
  simp only [logChart, UpperHalfPlane.I_im, one_pow, one_mul]
  congr 1
  rw [← exp_half_sq p.2]
  field_simp [(Real.exp_pos (p.2/2)).ne'] <;> ring

end Bolza.SpectralTrace.ConvolutionLineTestChart
