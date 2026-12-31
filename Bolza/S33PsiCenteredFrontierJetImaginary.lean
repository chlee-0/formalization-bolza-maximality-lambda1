/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.S33PsiCenteredFrontierJet

/-! Rotation of the value and derivative boxes by multiplication with the imaginary unit. -/

@[expose] public section
set_option autoImplicit false

namespace Bolza.S33PsiCenteredFrontierJetImaginary

open S33PsiCenteredFrontierJet (Jet Valid)
open S33PsiIntervalArithmetic (Interval)
open S33PsiRoundedComplex (ComplexBox)

def mulIBox (a : ComplexBox) : ComplexBox := ⟨a.im.neg, a.re⟩

def mulI (A : Jet) : Jet :=
  ⟨mulIBox A.value, mulIBox A.center, mulIBox A.first, mulIBox A.second⟩

private theorem contains_mulI {A : ComplexBox} {z : ℂ} (h : A.Contains z) :
    (mulIBox A).Contains (Complex.I * z) := by
  constructor
  · simpa only [mulIBox, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
      using Interval.contains_neg h.2
  · simpa only [mulIBox, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
      using h.1

theorem valid_mulI {S T : ComplexBox} {f : ℂ → ℂ → ℂ} {A : Jet}
    (h : Valid S T f A) : Valid S T (fun s t => Complex.I * f s t) (mulI A) := by
  refine ⟨contains_mulI h.center, fun s t hs ht => contains_mulI (h.value s t hs ht), ?_, ?_⟩
  · intro s t hs ht
    obtain ⟨d, hd, hb⟩ := h.first s t hs ht
    exact ⟨Complex.I * d, hd.const_mul Complex.I, contains_mulI hb⟩
  · intro s t hs ht
    obtain ⟨d, hd, hb⟩ := h.second s t hs ht
    exact ⟨Complex.I * d, hd.const_mul Complex.I, contains_mulI hb⟩

end Bolza.S33PsiCenteredFrontierJetImaginary

#print axioms Bolza.S33PsiCenteredFrontierJetImaginary.valid_mulI
