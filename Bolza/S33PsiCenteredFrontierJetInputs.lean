/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.S33PsiCenteredFrontierJet

/-! Input coordinates and rational constants for the centred derivative evaluator. -/

@[expose] public section
set_option autoImplicit false

namespace Bolza.S33PsiCenteredFrontierJetInputs

open S33PsiCenteredFrontierBox (centerInput centerInput_contains)
open S33PsiCenteredFrontierJet (Jet Valid)
open S33PsiRoundedComplex (ComplexBox contains_point point)

def realConstant (q : ℚ) : ComplexBox := ⟨point q, point 0⟩

theorem contains_realConstant (q : ℚ) :
    (realConstant q).Contains (q : ℂ) := by
  rw [← Complex.ofReal_ratCast]
  exact ⟨by simpa only [realConstant, Complex.ofReal_re] using contains_point q,
    by simpa only [realConstant, Rat.cast_zero, Complex.ofReal_im] using contains_point 0⟩

def constant (q : ℚ) : Jet :=
  ⟨realConstant q, realConstant q, realConstant 0, realConstant 0⟩

def firstInput (S : ComplexBox) : Jet :=
  ⟨S, centerInput S, realConstant 1, realConstant 0⟩

def secondInput (T : ComplexBox) : Jet :=
  ⟨T, centerInput T, realConstant 0, realConstant 1⟩

private theorem contains_zero : (realConstant 0).Contains (0 : ℂ) := by
  simpa only [Rat.cast_zero] using contains_realConstant 0

private theorem contains_one : (realConstant 1).Contains (1 : ℂ) := by
  simpa only [Rat.cast_one] using contains_realConstant 1

theorem valid_constant (S T : ComplexBox) (q : ℚ) :
    Valid S T (fun _ _ => (q : ℂ)) (constant q) := by
  refine ⟨contains_realConstant q, fun _ _ _ _ => contains_realConstant q, ?_, ?_⟩
  · intro s _ _ _
    exact ⟨0, hasDerivAt_const s (q : ℂ), contains_zero⟩
  · intro _ t _ _
    exact ⟨0, hasDerivAt_const t (q : ℂ), contains_zero⟩

theorem valid_firstInput (S T : ComplexBox) :
    Valid S T (fun s _ => s) (firstInput S) := by
  refine ⟨centerInput_contains S, fun _ _ hs _ => hs, ?_, ?_⟩
  · intro s _ _ _
    exact ⟨1, hasDerivAt_id s, contains_one⟩
  · intro s t _ _
    exact ⟨0, hasDerivAt_const t s, contains_zero⟩

theorem valid_secondInput (S T : ComplexBox) :
    Valid S T (fun _ t => t) (secondInput T) := by
  refine ⟨centerInput_contains T, fun _ _ _ ht => ht, ?_, ?_⟩
  · intro s t _ _
    exact ⟨0, hasDerivAt_const s t, contains_zero⟩
  · intro _ t _ _
    exact ⟨1, hasDerivAt_id t, contains_one⟩

end Bolza.S33PsiCenteredFrontierJetInputs
