/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.ReplayCheck
import Bolza.KYFiniteReplay.ReplayIntegerTrialCheck

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.ReplayIntegerCheck

open Basic (Cell Problem)
open Analytic (Tables)
open Replay (Visit)
open ReplaySegment (Segment)
open PaperSkeleton.RationalBoxes (Box)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)

abbrev run := ReplayCheck.runWith ReplayIntegerTrialCheck.check

theorem run_sound {problem : Problem} {data : Tables} {visits : List Visit}
    {before after : List Cell} {leaves : List Box}
    (physical : ∀ p, problem.admissible p → Admissible p)
    (h : run data visits before = some (after, leaves)) :
    Segment problem data before after visits leaves :=
  ReplayCheck.runWith_sound physical ReplayIntegerTrialCheck.sound h

end Bolza.KYFiniteReplay.ReplayIntegerCheck

#print axioms Bolza.KYFiniteReplay.ReplayIntegerCheck.run_sound
