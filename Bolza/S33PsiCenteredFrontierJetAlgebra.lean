/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.S33PsiCenteredFrontierJet
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Exact value and partial derivative boxes for sums and products. -/

@[expose] public section
set_option autoImplicit false

namespace Bolza.S33PsiCenteredFrontierJetAlgebra

open S33PsiCenteredFrontierJet (Jet Valid recenter valid_recenter)
open S33PsiRoundedComplex (ComplexBox)

def add (S T : ComplexBox) (A B : Jet) : Jet :=
  recenter S T ⟨A.value.add B.value, A.center.add B.center,
    A.first.add B.first, A.second.add B.second⟩

def mul (S T : ComplexBox) (A B : Jet) : Jet :=
  recenter S T ⟨A.value.mul B.value, A.center.mul B.center,
    (A.first.mul B.value).add (A.value.mul B.first),
    (A.second.mul B.value).add (A.value.mul B.second)⟩

theorem valid_add {S T : ComplexBox} {f g : ℂ → ℂ → ℂ} {A B : Jet}
    (hf : Valid S T f A) (hg : Valid S T g B) :
    Valid S T (fun s t => f s t + g s t) (add S T A B) := by
  unfold add
  apply valid_recenter
  refine ⟨ComplexBox.contains_add hf.center hg.center,
    fun s t hs ht => ComplexBox.contains_add (hf.value s t hs ht) (hg.value s t hs ht), ?_, ?_⟩
  · intro s t hs ht
    obtain ⟨d, hd, hdb⟩ := hf.first s t hs ht
    obtain ⟨e, he, heb⟩ := hg.first s t hs ht
    exact ⟨d + e, hd.fun_add he, ComplexBox.contains_add hdb heb⟩
  · intro s t hs ht
    obtain ⟨d, hd, hdb⟩ := hf.second s t hs ht
    obtain ⟨e, he, heb⟩ := hg.second s t hs ht
    exact ⟨d + e, hd.fun_add he, ComplexBox.contains_add hdb heb⟩

theorem valid_mul {S T : ComplexBox} {f g : ℂ → ℂ → ℂ} {A B : Jet}
    (hf : Valid S T f A) (hg : Valid S T g B) :
    Valid S T (fun s t => f s t * g s t) (mul S T A B) := by
  unfold mul
  apply valid_recenter
  refine ⟨ComplexBox.contains_mul hf.center hg.center,
    fun s t hs ht => ComplexBox.contains_mul (hf.value s t hs ht) (hg.value s t hs ht), ?_, ?_⟩
  · intro s t hs ht
    obtain ⟨d, hd, hdb⟩ := hf.first s t hs ht
    obtain ⟨e, he, heb⟩ := hg.first s t hs ht
    exact ⟨d * g s t + f s t * e, hd.fun_mul he,
      ComplexBox.contains_add (ComplexBox.contains_mul hdb (hg.value s t hs ht))
        (ComplexBox.contains_mul (hf.value s t hs ht) heb)⟩
  · intro s t hs ht
    obtain ⟨d, hd, hdb⟩ := hf.second s t hs ht
    obtain ⟨e, he, heb⟩ := hg.second s t hs ht
    exact ⟨d * g s t + f s t * e, hd.fun_mul he,
      ComplexBox.contains_add (ComplexBox.contains_mul hdb (hg.value s t hs ht))
        (ComplexBox.contains_mul (hf.value s t hs ht) heb)⟩

end Bolza.S33PsiCenteredFrontierJetAlgebra
