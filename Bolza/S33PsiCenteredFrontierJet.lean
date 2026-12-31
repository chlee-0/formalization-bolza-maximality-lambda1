/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.S33PsiCenteredCartesian

/-! Soundness of tightening intermediate value boxes in the centred evaluator. -/

@[expose] public section
set_option autoImplicit false

namespace Bolza.S33PsiCenteredFrontierJet

open S33PsiCenteredCartesian (centeredBox contains_centeredBox)
open S33PsiCenteredFrontierBox (centerPoint contains_intersect intersect)
open S33PsiRoundedComplex (ComplexBox)

structure Jet where
  value : ComplexBox
  center : ComplexBox
  first : ComplexBox
  second : ComplexBox

structure Valid (S T : ComplexBox) (f : ℂ → ℂ → ℂ) (J : Jet) : Prop where
  center : J.center.Contains (f (centerPoint S) (centerPoint T))
  value : ∀ s t, S.Contains s → T.Contains t → J.value.Contains (f s t)
  first : ∀ s t, S.Contains s → T.Contains t →
    ∃ d, HasDerivAt (fun z => f z t) d s ∧ J.first.Contains d
  second : ∀ s t, S.Contains s → T.Contains t →
    ∃ d, HasDerivAt (f s) d t ∧ J.second.Contains d

def recenter (S T : ComplexBox) (J : Jet) : Jet :=
  { J with value := intersect J.value (centeredBox S T J.center J.first J.second) }

private theorem first_deriv_valid {S T : ComplexBox} {f : ℂ → ℂ → ℂ} {J : Jet}
    (h : Valid S T f J) (s t : ℂ) (hs : S.Contains s) (ht : T.Contains t) :
    HasDerivAt (fun z => f z t) (deriv (fun z => f z t) s) s ∧
      J.first.Contains (deriv (fun z => f z t) s) := by
  obtain ⟨_, hd, hb⟩ := h.first s t hs ht
  rw [hd.deriv]
  exact ⟨hd, hb⟩

private theorem second_deriv_valid {S T : ComplexBox} {f : ℂ → ℂ → ℂ} {J : Jet}
    (h : Valid S T f J) (s t : ℂ) (hs : S.Contains s) (ht : T.Contains t) :
    HasDerivAt (f s) (deriv (f s) t) t ∧ J.second.Contains (deriv (f s) t) := by
  obtain ⟨_, hd, hb⟩ := h.second s t hs ht
  rw [hd.deriv]
  exact ⟨hd, hb⟩

theorem valid_recenter {S T : ComplexBox} {f : ℂ → ℂ → ℂ} {J : Jet}
    (h : Valid S T f J) : Valid S T f (recenter S T J) := by
  refine ⟨h.center, ?_, h.first, h.second⟩
  intro s t hs ht
  exact contains_intersect (h.value s t hs ht)
    (contains_centeredBox f hs ht h.center
      (fun x y => deriv (fun z => f z y) x) (fun x y => deriv (f x) y)
      (first_deriv_valid h) (second_deriv_valid h))

end Bolza.S33PsiCenteredFrontierJet
