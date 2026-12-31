/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.S33PsiCenteredFrontierJet
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Composition with an independently enclosed holomorphic scalar function. -/

@[expose] public section
set_option autoImplicit false

namespace Bolza.S33PsiCenteredFrontierJetUnary

open S33PsiCenteredFrontierBox (centerPoint)
open S33PsiCenteredFrontierJet (Jet Valid recenter valid_recenter)
open S33PsiRoundedComplex (ComplexBox)

def unary (S T : ComplexBox) (A : Jet) (V C D : ComplexBox) : Jet :=
  recenter S T ⟨V, C, D.mul A.first, D.mul A.second⟩

theorem valid_unary {S T : ComplexBox} {f : ℂ → ℂ → ℂ} {g : ℂ → ℂ}
    {A : Jet} {V C D : ComplexBox} (hf : Valid S T f A)
    (hv : ∀ z, A.value.Contains z → V.Contains (g z))
    (hc : ∀ z, A.center.Contains z → C.Contains (g z))
    (hd : ∀ z, A.value.Contains z → ∃ d, HasDerivAt g d z ∧ D.Contains d) :
    Valid S T (fun s t => g (f s t)) (unary S T A V C D) := by
  unfold unary
  apply valid_recenter
  refine ⟨hc _ hf.center, fun s t hs ht => hv _ (hf.value s t hs ht), ?_, ?_⟩
  · intro s t hs ht
    obtain ⟨d, hd₁, hd₂⟩ := hd _ (hf.value s t hs ht)
    obtain ⟨e, he₁, he₂⟩ := hf.first s t hs ht
    exact ⟨d * e, hd₁.comp s he₁, ComplexBox.contains_mul hd₂ he₂⟩
  · intro s t hs ht
    obtain ⟨d, hd₁, hd₂⟩ := hd _ (hf.value s t hs ht)
    obtain ⟨e, he₁, he₂⟩ := hf.second s t hs ht
    exact ⟨d * e, hd₁.comp t he₁, ComplexBox.contains_mul hd₂ he₂⟩

end Bolza.S33PsiCenteredFrontierJetUnary
