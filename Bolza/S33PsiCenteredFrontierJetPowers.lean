/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.S33PsiCenteredFrontierJetAlgebra
public import Bolza.S33PsiCenteredFrontierJetInputs
public import Bolza.S33PsiPrecisionComplex

/-! Signs and natural powers used in the chart and polynomial replay. -/

@[expose] public section
set_option autoImplicit false

namespace Bolza.S33PsiCenteredFrontierJetPowers

open S33PsiCenteredFrontierJet (Jet Valid)
open S33PsiCenteredFrontierJetAlgebra (add mul valid_add valid_mul)
open S33PsiCenteredFrontierJetInputs (constant valid_constant)
open S33PsiPrecisionComplex (contains_negate negate)
open S33PsiRoundedComplex (ComplexBox)

def neg (A : Jet) : Jet :=
  ⟨negate A.value, negate A.center, negate A.first, negate A.second⟩

theorem valid_neg {S T : ComplexBox} {f : ℂ → ℂ → ℂ} {A : Jet}
    (h : Valid S T f A) : Valid S T (fun s t => -f s t) (neg A) := by
  refine ⟨contains_negate h.center, fun s t hs ht => contains_negate (h.value s t hs ht), ?_, ?_⟩
  · intro s t hs ht
    obtain ⟨d, hd, hb⟩ := h.first s t hs ht
    exact ⟨-d, hd.fun_neg, contains_negate hb⟩
  · intro s t hs ht
    obtain ⟨d, hd, hb⟩ := h.second s t hs ht
    exact ⟨-d, hd.fun_neg, contains_negate hb⟩

def sub (S T : ComplexBox) (A B : Jet) : Jet := add S T A (neg B)

theorem valid_sub {S T : ComplexBox} {f g : ℂ → ℂ → ℂ} {A B : Jet}
    (hf : Valid S T f A) (hg : Valid S T g B) :
    Valid S T (fun s t => f s t - g s t) (sub S T A B) := by
  simpa only [sub, sub_eq_add_neg] using valid_add hf (valid_neg hg)

def pow (S T : ComplexBox) (A : Jet) : ℕ → Jet
  | 0 => constant 1
  | n + 1 => mul S T (pow S T A n) A

theorem valid_pow {S T : ComplexBox} {f : ℂ → ℂ → ℂ} {A : Jet}
    (h : Valid S T f A) (n : ℕ) : Valid S T (fun s t => f s t ^ n) (pow S T A n) := by
  induction n with
  | zero =>
    simpa only [pow, pow_zero, Rat.cast_one] using valid_constant S T 1
  | succ n ih =>
    simpa only [pow, pow_succ] using valid_mul ih h

end Bolza.S33PsiCenteredFrontierJetPowers
