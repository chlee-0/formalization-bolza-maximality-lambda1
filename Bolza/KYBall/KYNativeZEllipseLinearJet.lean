/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.S33PsiCenteredFrontierJetInputs

/-! Linear box operations used in the KY frontier evaluation. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZEllipseLinearJet

open S33PsiIntervalArithmetic (Interval)
open S33PsiRoundedComplex (ComplexBox point)
open S33PsiCenteredFrontierJet (Jet Valid)
open S33PsiCenteredFrontierJetInputs (realConstant contains_realConstant)

def intervalConstant (I : Interval) : Jet :=
  ⟨⟨I, point 0⟩, ⟨I, point 0⟩, realConstant 0, realConstant 0⟩

theorem valid_intervalConstant (S T : ComplexBox) {I : Interval} {x : ℝ}
    (hx : I.Contains x) : Valid S T (fun _ _ => (x : ℂ)) (intervalConstant I) := by
  have hValue : (⟨I, point 0⟩ : ComplexBox).Contains (x : ℂ) := by
    exact ⟨by simpa only [Complex.ofReal_re] using hx,
      by simpa only [Complex.ofReal_im, Rat.cast_zero] using S33PsiRoundedComplex.contains_point 0⟩
  have hZero : (realConstant 0).Contains (0 : ℂ) := by
    simpa only [Rat.cast_zero] using contains_realConstant 0
  refine ⟨hValue, fun _ _ _ _ => hValue, ?_, ?_⟩
  · intro s _ _ _
    exact ⟨0, hasDerivAt_const s (x : ℂ), hZero⟩
  · intro _ t _ _
    exact ⟨0, hasDerivAt_const t (x : ℂ), hZero⟩

def linear (mapBox : ComplexBox → ComplexBox) (A : Jet) : Jet :=
  ⟨mapBox A.value, mapBox A.center, mapBox A.first, mapBox A.second⟩

theorem valid_linear {S T : ComplexBox} {f : ℂ → ℂ → ℂ} {A : Jet}
    {mapBox : ComplexBox → ComplexBox} {c : ℂ}
    (hMap : ∀ {B z}, B.Contains z → (mapBox B).Contains (z * c))
    (hA : Valid S T f A) : Valid S T (fun s t => f s t * c) (linear mapBox A) := by
  refine ⟨hMap hA.center, fun s t hs ht => hMap (hA.value s t hs ht), ?_, ?_⟩
  · intro s t hs ht
    obtain ⟨d, hd, hb⟩ := hA.first s t hs ht
    exact ⟨d * c, hd.mul_const c, hMap hb⟩
  · intro s t hs ht
    obtain ⟨d, hd, hb⟩ := hA.second s t hs ht
    exact ⟨d * c, hd.mul_const c, hMap hb⟩

def turnBox (z : ComplexBox) : ComplexBox := ⟨z.re.add z.im, z.im.add z.re.neg⟩

def turnPartnerBox (z : ComplexBox) : ComplexBox := ⟨z.re.add z.im.neg, z.im.add z.re⟩

theorem contains_turnBox {B : ComplexBox} {z : ℂ} (h : B.Contains z) :
    (turnBox B).Contains (z * (1 - Complex.I)) := by
  constructor
  · simpa only [turnBox, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.I_re,
      Complex.sub_im, Complex.one_im, Complex.I_im, sub_zero, zero_sub, mul_one, mul_neg,
      sub_neg_eq_add] using Interval.contains_add h.1 h.2
  · simpa only [turnBox, Complex.mul_im, Complex.sub_re, Complex.one_re, Complex.I_re,
      Complex.sub_im, Complex.one_im, Complex.I_im, sub_zero, zero_sub, mul_one, mul_neg,
      add_comm] using Interval.contains_add h.2 (Interval.contains_neg h.1)

theorem contains_turnPartnerBox {B : ComplexBox} {z : ℂ} (h : B.Contains z) :
    (turnPartnerBox B).Contains (z * (1 + Complex.I)) := by
  constructor
  · simpa only [turnPartnerBox, Complex.mul_re, Complex.add_re, Complex.one_re, Complex.I_re,
      Complex.add_im, Complex.one_im, Complex.I_im, add_zero, zero_add, mul_one,
      sub_eq_add_neg] using Interval.contains_add h.1 (Interval.contains_neg h.2)
  · simpa only [turnPartnerBox, Complex.mul_im, Complex.add_re, Complex.one_re, Complex.I_re,
      Complex.add_im, Complex.one_im, Complex.I_im, add_zero, zero_add, mul_one, add_comm]
      using Interval.contains_add h.2 h.1

end Bolza.KYBall.KYNativeZEllipseLinearJet

#print axioms Bolza.KYBall.KYNativeZEllipseLinearJet.valid_intervalConstant
#print axioms Bolza.KYBall.KYNativeZEllipseLinearJet.valid_linear
#print axioms Bolza.KYBall.KYNativeZEllipseLinearJet.contains_turnBox
#print axioms Bolza.KYBall.KYNativeZEllipseLinearJet.contains_turnPartnerBox
