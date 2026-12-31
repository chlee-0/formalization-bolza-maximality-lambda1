/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankTargetOverlap
import all Bolza.CutMeshPlanarNormalBandSlotTrace
import all Bolza.CutMeshPlanarNormalPairMidpoints
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankTailCoordinates

open Set Metric Model Geodesics
open CutMeshDualTree CutMeshEqualityPantsForest CutMeshEqualityPantsEdgeInterval
open TorusTwoHoledCutMeshCore
open CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalBandSlotTrace
open CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalMarkedCircle
open CutMeshPlanarNormalCircleChords CutMeshPlanarNormalForestWindows
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalChordLine
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalPairMidpoints
open HighSystoleGeometryBetaFourBankChambers

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val} {D : Pieces c₀ α} {k : Fin D.count}
variable {T : PieceMesh D k} {removed : Finset (Fin T.e)}

abbrev WindowSide (T : PieceMesh D k) (removed : Finset (Fin T.e)) :=
  ForestLabel T removed × Bool

def bankSlot (B : FourBankChambers T removed) (p : WindowSide T removed) :
    RetainedSlot T.mesh removed := if p.2 then B.right p.1 else B.left p.1

def bankLevel (B : FourBankChambers T removed) (p : WindowSide T removed) :
    unitInterval ≃ₜ unitInterval := if p.2 then (B.window p.1).rightMap else (B.window p.1).leftMap

abbrev bandSet (B : FourBankChambers T removed) (i : ForestLabel T removed) : Set ℂ :=
  let m := roundPoint ∘ circleMidpoint T.cells B.disk B.rim
  closedBand (m (B.left i)) (m (B.right i)) (B.window i).width

abbrev bandScore (B : FourBankChambers T removed) (i : ForestLabel T removed) (z : ℂ) : ℝ :=
  let m := roundPoint ∘ circleMidpoint T.cells B.disk B.rim
  chordSide (m (B.left i)) (m (B.right i)) z

abbrev bankRim (B : FourBankChambers T removed) (p : WindowSide T removed) (u : unitInterval) : ℂ :=
  roundSlot T.cells B.disk B.rim (bankSlot B p) (edgeInterval.symm u)

theorem bankSlot_label (B : FourBankChambers T removed) (p : WindowSide T removed) :
    slotLabel (bankSlot B p) = p.1.val := by
  obtain ⟨i, b⟩ := p
  cases b
  · exact (B.pairSlots i).2.1
  · exact (B.pairSlots i).2.2

theorem bankSlot_injective (B : FourBankChambers T removed) : Function.Injective (bankSlot B) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ he
  have hij : i = j := Subtype.ext ((bankSlot_label B (i, b)).symm.trans
    ((congrArg slotLabel he).trans (bankSlot_label B (j, c))))
  subst j
  cases b <;> cases c
  · rfl
  · exact ((B.pairSlots i).1 he).elim
  · exact ((B.pairSlots i).1 he.symm).elim
  · rfl

theorem bankSlot_of_forest_label (B : FourBankChambers T removed) (s : RetainedSlot T.mesh removed)
    (hs : slotLabel s ∈ forestEdges T.mesh removed) : ∃ p, bankSlot B p = s := by
  let i : ForestLabel T removed := ⟨slotLabel s, hs⟩
  have hl := (B.pairSlots i).2.1
  have hr := (B.pairSlots i).2.2
  have hL : slotLabel (B.left i) ∈ forestEdges T.mesh removed := by rw [hl]; exact hs
  rcases pair_slot_cases (B.pairSlots i).1 (hl.trans hr.symm) hL
    (r := s) hl.symm with h | h
  · exact ⟨(i, false), Subtype.ext h.symm⟩
  · exact ⟨(i, true), Subtype.ext h.symm⟩

theorem bankLevel_zero (B : FourBankChambers T removed) (p : WindowSide T removed) :
    bankLevel B p 0 = 0 := by
  obtain ⟨i, b⟩ := p
  cases b
  · exact (B.window i).left_zero
  · exact (B.window i).right_zero

theorem bankLevel_one (B : FourBankChambers T removed) (p : WindowSide T removed) :
    bankLevel B p 1 = 1 := by
  obtain ⟨i, b⟩ := p
  cases b
  · exact (B.window i).left_one
  · exact (B.window i).right_one

/-- The normalized transverse coordinate reads the same window on
both original slots, including its two exact endpoints. -/
theorem bankRim_window (B : FourBankChambers T removed) (tree : DualTree T.mesh Finset.univ removed)
    (p : WindowSide T removed) (u : unitInterval) :
    (bankRim B p u ∈ bandSet B p.1 ↔
      ∃ t, bankLevel B p u = windowParameter ((B.window p.1).levels t)) ∧
    ∀ t, bankLevel B p u = windowParameter ((B.window p.1).levels t) →
      bandScore B p.1 (bankRim B p u) = t.val := by
  obtain ⟨i, b⟩ := p
  let W := B.window i
  cases b
  · refine ⟨?_, ?_⟩
    · exact CutMeshPlanarNormalBandSlotTrace.slot_trace_iff T.cells tree B.disk B.rim
        (B.left i) (B.right i) (B.pairSlots i).1 W.leftParam W.rightParam W.levels
        W.leftMap W.rightMap W.right_zero W.right_one W.left_match W.right_match _ W.trace_exact u
    · intro t ht
      have he := W.leftMap.injective (ht.trans (W.left_match t).symm)
      exact (congrArg (fun x => bandScore B i (bankRim B (i, false) x)) he).trans (W.left_level t)
  · refine ⟨?_, ?_⟩
    · exact CutMeshPlanarNormalBandSlotTrace.slot_trace_iff T.cells tree B.disk B.rim
        (B.right i) (B.left i) (B.pairSlots i).1.symm W.rightParam W.leftParam W.levels
        W.rightMap W.leftMap W.left_zero W.left_one W.right_match W.left_match _
        (by rw [union_comm]; exact W.trace_exact) u
    · intro t ht
      have he := W.rightMap.injective (ht.trans (W.right_match t).symm)
      exact (congrArg (fun x => bandScore B i (bankRim B (i, true) x)) he).trans (W.right_level t)

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankTailCoordinates
