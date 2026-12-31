/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.S33PsiRoundedComplex
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Cartesian mean-value enclosure on the straight segment between two points. -/

@[expose] public section
set_option autoImplicit false

namespace Bolza.S33PsiCenteredFrontierMeanValue

open Set
open S33PsiIntervalArithmetic (Interval)
open S33PsiRoundedComplex (ComplexBox)

private def segmentPoint (a b : ℂ) (u : ℝ) : ℂ :=
  a + (u : ℂ) * (b - a)

private theorem contains_affine {A : Interval} {a b u : ℝ}
    (ha : A.Contains a) (hb : A.Contains b) (hu : u ∈ Icc (0 : ℝ) 1) :
    A.Contains (a + u * (b - a)) := by
  have h := sub_nonneg.mpr hu.2
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left ha.1 h, mul_le_mul_of_nonneg_left hb.1 hu.1]
  · nlinarith only [mul_le_mul_of_nonneg_left ha.2 h, mul_le_mul_of_nonneg_left hb.2 hu.1]

private theorem contains_segmentPoint {A : ComplexBox} {a b : ℂ}
    (ha : A.Contains a) (hb : A.Contains b) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    A.Contains (segmentPoint a b u) :=
  ⟨by simpa only [segmentPoint, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero] using contains_affine ha.1 hb.1 hu,
   by simpa only [segmentPoint, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero] using contains_affine ha.2 hb.2 hu⟩

private theorem segmentPoint_hasDerivAt (a b : ℂ) (u : ℝ) :
    HasDerivAt (segmentPoint a b) (b - a) u := by
  simpa only [segmentPoint, Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using!
    ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (b - a)).const_add a

private theorem contains_increment01 {F D : ℝ → ℂ} {B : ComplexBox}
    (hF : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt F (D u) u)
    (hD : ∀ u ∈ Icc (0 : ℝ) 1, B.Contains (D u)) :
    B.Contains (F 1 - F 0) := by
  have hcont : ContinuousOn F (Icc (0 : ℝ) 1) :=
    fun u hu => (hF u hu).continuousAt.continuousWithinAt
  have hRe (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun t => (F t).re) (D u).re u :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (hF u (Ioo_subset_Icc_self hu))
  have hIm (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun t => (F t).im) (D u).im u :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt u (hF u (Ioo_subset_Icc_self hu))
  obtain ⟨u, hu, hre⟩ := exists_hasDerivAt_eq_slope
    (fun t => (F t).re) (fun t => (D t).re) (zero_lt_one : (0 : ℝ) < 1)
    (Complex.continuous_re.comp_continuousOn hcont) hRe
  obtain ⟨v, hv, him⟩ := exists_hasDerivAt_eq_slope
    (fun t => (F t).im) (fun t => (D t).im) (zero_lt_one : (0 : ℝ) < 1)
    (Complex.continuous_im.comp_continuousOn hcont) hIm
  simp only [sub_zero, div_one] at hre him
  exact ⟨by rw [Complex.sub_re, ← hre]; exact (hD u (Ioo_subset_Icc_self hu)).1,
    by rw [Complex.sub_im, ← him]; exact (hD v (Ioo_subset_Icc_self hv)).2⟩

/-- Real and imaginary increments may use different mean-value points. -/
theorem contains_segmentIncrement {f df : ℂ → ℂ} {A D W : ComplexBox} {a b : ℂ}
    (ha : A.Contains a) (hb : A.Contains b) (hw : W.Contains (b - a))
    (hf : ∀ z, A.Contains z → HasDerivAt f (df z) z)
    (hd : ∀ z, A.Contains z → D.Contains (df z)) :
    (D.mul W).Contains (f b - f a) := by
  have hF (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (f ∘ segmentPoint a b) ((b - a) * df (segmentPoint a b u)) u := by
    simpa only [smul_eq_mul] using
      (hf _ (contains_segmentPoint ha hb hu)).scomp u (segmentPoint_hasDerivAt a b u)
  have hD (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      (D.mul W).Contains ((b - a) * df (segmentPoint a b u)) := by
    rw [mul_comm]
    exact ComplexBox.contains_mul (hd _ (contains_segmentPoint ha hb hu)) hw
  have h0 : segmentPoint a b 0 = a := by simp [segmentPoint]
  have h1 : segmentPoint a b 1 = b := by
    simp only [segmentPoint, Complex.ofReal_one, one_mul]
    abel
  simpa only [Function.comp_apply, h0, h1] using contains_increment01 hF hD

end Bolza.S33PsiCenteredFrontierMeanValue
