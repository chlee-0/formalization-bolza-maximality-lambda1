/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.PhaseLookup
import Bolza.S33PsiPrecisionRounding

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.PhaseGrid

open Basic (Interval)

/-- Outward rounding from the Taylor evaluator's `2^-96` units to the
`2^-60` grid used by the replay's leaf arithmetic. -/
def round (I : Interval) : Interval :=
  let J := S33PsiPrecisionRounding.roundOut 60 ⟨I.lo, I.hi⟩
  ⟨J.lo, J.hi⟩

theorem round_contains {I : Interval} {x : ℝ} (h : I.contains x) :
    (round I).contains x :=
  S33PsiPrecisionRounding.contains_roundOut 60 (a := ⟨I.lo, I.hi⟩) h

def phase (k : ℤ) : Option (Interval × Interval) :=
  (PhaseLookup.phase k).map (fun (C, S) => (round C, round S))

theorem phase_sound {k : ℤ} {C S : Interval} (h : phase k = some (C, S)) :
    C.contains (Real.cos (Real.pi * (k : ℝ) / 4096)) ∧
      S.contains (Real.sin (Real.pi * (k : ℝ) / 4096)) := by
  unfold phase at h
  cases hp : PhaseLookup.phase k with
  | none => simp [hp] at h
  | some CS =>
      obtain ⟨Cp, Sp⟩ := CS
      have he : (round Cp, round Sp) = (C, S) :=
        Option.some.inj (by simpa only [hp, Option.map_some] using h)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      have hb := PhaseLookup.phase_sound hp
      exact ⟨round_contains hb.1, round_contains hb.2⟩

end Bolza.KYFiniteReplay.PhaseGrid

#print axioms Bolza.KYFiniteReplay.PhaseGrid.round_contains
#print axioms Bolza.KYFiniteReplay.PhaseGrid.phase_sound
