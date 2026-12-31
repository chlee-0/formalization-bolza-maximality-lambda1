/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Convex.PathConnected
import Bolza.PaperSkeleton.Straightening.CrosscutSeparation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesReturnSpan

open Set

variable {Y : Type*} [TopologicalSpace Y]

/-- Follow a parametrized line between two parameters in the specified order. -/
def spanPath (F : C(ℝ, Y)) (s t : ℝ) : Path (F s) (F t) :=
  (Path.segment s t).map F.continuous

theorem range_spanPath (F : C(ℝ, Y)) (s t : ℝ) :
    range (spanPath F s t) = F '' uIcc s t := by
  change range ((Path.segment s t).map F.continuous) = _
  rw [Path.map_coe, range_comp, Path.range_segment, segment_eq_uIcc]

theorem injective_spanPath (F : C(ℝ, Y)) (hi : Function.Injective F)
    {s t : ℝ} (hst : s ≠ t) : Function.Injective (spanPath F s t) :=
  hi.comp (Path.segment_injective_of_ne hst)

end Bolza.G4TorusSidesReturnSpan
