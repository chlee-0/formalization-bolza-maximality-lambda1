/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Replay

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.ReplaySegment

open Replay (Checked Visit TrimsChecked trimAll)
open Basic (Cell Problem)
open Analytic (Tables)
open PaperSkeleton.RationalBoxes (Box)

/-- A checked prefix continues from its exact pending cells, in preorder.
It contributes its own visits and leaves before those of the continuation. -/
def Segment (problem : Problem) (data : Tables) (before after : List Cell)
    (visits : List Visit) (leaves : List Box) : Prop :=
  ∀ {tail : List Visit} {more : List Box},
    Checked problem data after tail more →
      Checked problem data before (visits ++ tail) (leaves ++ more)

theorem Segment.one {problem : Problem} {data : Tables} {Q : Cell} {pending : List Cell}
    {v : Visit} (hTrims : TrimsChecked problem data Q v.trims)
    (hAction : v.action.checked problem data (trimAll Q v.trims)) :
    Segment problem data (Q :: pending) (v.action.children (trimAll Q v.trims) ++ pending)
      [v] (v.action.leaves (trimAll Q v.trims)) := by
  intro tail more h
  exact Checked.visit hTrims hAction h

theorem Segment.append {problem : Problem} {data : Tables} {before middle after : List Cell}
    {vs ws : List Visit} {ls ms : List Box}
    (front : Segment problem data before middle vs ls)
    (back : Segment problem data middle after ws ms) :
    Segment problem data before after (vs ++ ws) (ls ++ ms) := by
  intro tail more h
  simpa only [List.append_assoc] using front (back h)

theorem Segment.finish {problem : Problem} {data : Tables} {roots : List Cell}
    {visits : List Visit} {leaves : List Box}
    (segment : Segment problem data roots [] visits leaves) :
    Checked problem data roots visits leaves := by
  simpa only [List.append_nil] using segment Checked.done

end Bolza.KYFiniteReplay.ReplaySegment

#print axioms Bolza.KYFiniteReplay.ReplaySegment.Segment.one
#print axioms Bolza.KYFiniteReplay.ReplaySegment.Segment.append
#print axioms Bolza.KYFiniteReplay.ReplaySegment.Segment.finish
