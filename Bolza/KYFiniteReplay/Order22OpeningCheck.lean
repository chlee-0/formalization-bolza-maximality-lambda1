/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22Data
import Bolza.KYFiniteReplay.ReplayIntegerCheck
import Bolza.KYFiniteReplay.RootCover
import Bolza.KYFiniteReplay.LeafCutoff
import Bolza.KYFiniteReplay.Order22Comparison

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.ReplayOpening

open Basic (Bits Cell)

private def lower (i : Fin 3) : TwistGeometry.Trim := .lower i (1077 / 4096)
private def cuts : Fin 3 → ℚ := fun _ => 1562 / 4096

private def low : Bits := (false, false, false)
private def root := RootCover.cell 0 0 0 true true
private def node₁ := LengthSplit.child root low
private def node₂ := LengthSplit.child node₁ low
private def node₃ := LengthSplit.child node₂ low
private def rest₀ := RootCover.roots.drop 1
private def rest₁ := (LengthSplit.children root).drop 1 ++ rest₀
private def rest₂ := (LengthSplit.children node₁).drop 1 ++ rest₁
private def rest₃ := (LengthSplit.children node₂).drop 1 ++ rest₂

private def trim₀ := (lower 0).apply node₃
private def trim₁ := (lower 1).apply trim₀
private def trim₂ := (lower 2).apply trim₁

def pending : List Cell := TwistGeometry.children trim₂ cuts ++ rest₃

/-- The cell at the head of the schedule after the opening batch. -/
def firstPending : Cell := TwistGeometry.child trim₂ cuts low

end Bolza.KYFiniteReplay.ReplayOpening

namespace Bolza.KYFiniteReplay.TrialVisit5

open Basic (Cell)

def cell : Cell := ReplayOpening.firstPending

end Bolza.KYFiniteReplay.TrialVisit5

namespace Bolza.KYFiniteReplay.TrialVisits67

open Basic (Cell)

/-- The two cells immediately after visit 5 in the order-22 cutoff export. -/
def cell : Bool → Cell
  | false => ReplayOpening.pending[1]'(by decide +kernel)
  | true => ReplayOpening.pending[2]'(by decide +kernel)

def pending : List Cell := ReplayOpening.pending.drop 3

end Bolza.KYFiniteReplay.TrialVisits67

namespace Bolza.KYFiniteReplay.TrialVisits910

open Basic (Cell)

private def splitCell : Cell := TrialVisits67.pending[0]'(by decide +kernel)
private def afterSplit : List Cell := LengthSplit.children splitCell ++ TrialVisits67.pending.tail

/-- The first two length children of visit 8 in the order-22 cutoff export. -/
def cell : Bool → Cell
  | false => afterSplit[0]'(by decide +kernel)
  | true => afterSplit[1]'(by decide +kernel)

private def leftKey : Bool → ℤ
  | false => 1285
  | true => 1185

private def trim (later : Bool) : TwistGeometry.Trim := .lower 0 ((leftKey later : ℚ) / 4096)

def trimmed (later : Bool) : Cell := (trim later).apply (cell later)

def pending : List Cell := afterSplit.drop 2

end Bolza.KYFiniteReplay.TrialVisits910

namespace Bolza.KYFiniteReplay.Order22OpeningCheck

open Basic (Cell Problem)
open PaperSkeleton.RationalBoxes (Box)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)
open ReplaySegment (Segment)

private def gateCheck (visits : List Replay.Visit) (before after : List Cell) (leaves : List Box) :
    Bool :=
  compareResult (ReplayIntegerCheck.run Order22Data.data visits before) after leaves

private theorem gate_sound {visits : List Replay.Visit} {before after : List Cell}
    {leaves : List Box} (hGate : gateCheck visits before after leaves = true) :
    ReplayIntegerCheck.run Order22Data.data visits before = some (after, leaves) :=
  compareResult_sound hGate

private def first := Order22Data.openingVisits.take 4
private def second := (Order22Data.openingVisits.drop 4).take 1
private def third := (Order22Data.openingVisits.drop 5).take 2
private def last := Order22Data.openingVisits.drop 7

private def firstTrialLeaf := TrialVisit5.cell.box
private def nextTrialLeaves := [(TrialVisits67.cell false).box, (TrialVisits67.cell true).box]
private def lastTrialLeaves := [(TrialVisits910.trimmed false).box, (TrialVisits910.trimmed true).box]

set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

theorem first_gate :
    gateCheck first RootCover.roots ReplayOpening.pending [] = true := by decide +kernel

theorem second_gate :
    gateCheck second ReplayOpening.pending ReplayOpening.pending.tail [firstTrialLeaf] = true := by
  decide +kernel

theorem third_gate :
    gateCheck third ReplayOpening.pending.tail TrialVisits67.pending nextTrialLeaves = true := by
  decide +kernel

theorem last_gate :
    gateCheck last TrialVisits67.pending TrialVisits910.pending lastTrialLeaves = true := by
  decide +kernel

def openingLeaves : List Box := [firstTrialLeaf] ++ nextTrialLeaves ++ lastTrialLeaves

theorem checked_prefix (problem : Problem) (physical : ∀ p, problem.admissible p → Admissible p) :
    Segment problem Order22Data.data RootCover.roots TrialVisits910.pending
      Order22Data.openingVisits openingLeaves := by
  have h1 : Segment problem Order22Data.data RootCover.roots ReplayOpening.pending first [] :=
    ReplayIntegerCheck.run_sound physical (gate_sound first_gate)
  have h2 : Segment problem Order22Data.data ReplayOpening.pending ReplayOpening.pending.tail
      second [firstTrialLeaf] := ReplayIntegerCheck.run_sound physical (gate_sound second_gate)
  have h3 : Segment problem Order22Data.data ReplayOpening.pending.tail TrialVisits67.pending
      third nextTrialLeaves := ReplayIntegerCheck.run_sound physical (gate_sound third_gate)
  have h4 : Segment problem Order22Data.data TrialVisits67.pending TrialVisits910.pending
      last lastTrialLeaves := ReplayIntegerCheck.run_sound physical (gate_sound last_gate)
  intro tail more h
  exact Segment.append (Segment.append (Segment.append h1 h2) h3) h4
    (tail := tail) (more := more) h

end Bolza.KYFiniteReplay.Order22OpeningCheck

#print axioms Bolza.KYFiniteReplay.Order22OpeningCheck.first_gate
#print axioms Bolza.KYFiniteReplay.Order22OpeningCheck.second_gate
#print axioms Bolza.KYFiniteReplay.Order22OpeningCheck.third_gate
#print axioms Bolza.KYFiniteReplay.Order22OpeningCheck.last_gate
#print axioms Bolza.KYFiniteReplay.Order22OpeningCheck.checked_prefix
