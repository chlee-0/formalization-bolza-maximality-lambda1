/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2TriangleMap.TauCetiR2
public import Bolza.PaperSkeleton.Reference

/-! The paper skeleton's reference geometry from the full R2 witness. -/

@[expose] public section

noncomputable section

namespace Bolza.R2TriangleMap.TauCetiBolzaWitness

/-- Select the geometry together with its deck-group inclusion. -/
def bolzaWitness : PaperSkeleton.Reference.BolzaWitness :=
  ⟨Classical.choose TauCetiR2.r2_proved, Classical.choose_spec TauCetiR2.r2_proved⟩

end Bolza.R2TriangleMap.TauCetiBolzaWitness
