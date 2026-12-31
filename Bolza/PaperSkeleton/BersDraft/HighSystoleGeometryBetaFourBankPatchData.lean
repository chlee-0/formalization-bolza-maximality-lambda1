/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankChambers
public import Bolza.CutMeshPlanarNormalActualBandFibre
public import Bolza.CutMeshPlanarNormalCappedPatchRange
import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankPatchData

open Set Topology Metric Model Geodesics
open CutMeshDualTree CutMeshEqualityPantsForest CutMeshEqualityPantsDisk CutMeshEqualityPantsZip
open CutMeshEqualityPantsEdgeInterval
open TorusTwoHoledCutMeshCore HighSystoleGeometryBetaFourBankChambers
open CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalMarkedCircle CutMeshPlanarNormalCircleChords
open CutMeshPlanarNormalForestWindows
open CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalBandDepth CutMeshPlanarNormalBandSideLabels CutMeshPlanarNormalBandPatchMap
open CutMeshPlanarNormalActualBandFibre CutMeshPlanarNormalChordLine
open CutMeshPlanarNormalSphereDisks CutMeshPlanarNormalSphereCapInversion
open CutMeshPlanarNormalCappedPatchRange

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val}
variable {D : Pieces c₀ α} {k : Fin D.count}

/-- Choose one system of band rectangles for both the original
cut-rim traces and the target chamber attachments. -/
theorem exists_four_bank_patch_data (T : PieceMesh D k) {removed : Finset (Fin T.e)}
    (tree : DualTree T.mesh Finset.univ removed) (B : FourBankChambers T removed) :
    let J := ForestLabel T removed
    let m := roundPoint ∘ circleMidpoint T.cells B.disk B.rim
    let P := m ∘ B.left
    let Q := m ∘ B.right
    let w := fun i => (B.window i).width
    let K := ⋃ i, interior (B.cap i)
    ∃ (F : ∀ i : J, (LevelInterval (w i) × unitInterval) ≃ₜ ↥(closedBand (P i) (Q i) (w i)))
      (d : J → Bool),
      (∀ i t u, chordSide (P i) (Q i) (F i (t, u)).val = t.val ∧
        ((F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1)) ∧
      (∀ i t, (halfBandDisk (F i) (d i) (t, 0)).val =
        roundSlot T.cells B.disk B.rim (B.left i) (edgeInterval.symm ((B.window i).leftParam t)) ∧
        (halfBandDisk (F i) (!(d i)) (t, 0)).val =
        roundSlot T.cells B.disk B.rim (B.right i) (edgeInterval.symm ((B.window i).rightParam t))) ∧
      (∀ i t s, halfBandDisk (F i) (d i) (t, 1) = halfBandDisk (F i) (!(d i)) (s, 1) ↔
        Quot.mk (forestIdentification T.cells removed) (cutSide T.cells removed (B.left i).val
          (edgeInterval.symm (windowParameter ((B.window i).levels t)))) =
        Quot.mk (forestIdentification T.cells removed) (cutSide T.cells removed (B.right i).val
          (edgeInterval.symm (windowParameter ((B.window i).levels s))))) ∧
      range roundSphereBack ∪
        (includeComplex '' ((⋃ i, closedBand (P i) (Q i) (w i)) ∪
          (⋃ s, closure (strictChamber P Q w s) \ K))) =
        (⋃ i, includeComplex '' interior (B.cap i))ᶜ := by
  let J := ForestLabel T removed
  let m := roundPoint ∘ circleMidpoint T.cells B.disk B.rim
  let P := m ∘ B.left
  let Q := m ∘ B.right
  let w := fun i => (B.window i).width
  have hex (i : J) := exists_slot_labelled_band_rectangle T.cells B.disk B.rim
    (B.left i) (B.right i) (B.window i)
  choose F hF u v hu hv huv hslots using hex
  have hchoose (i : J) : ∃ b : Bool, bandDepth b 0 = u i ∧ bandDepth (!b) 0 = v i := by
    rcases hu i with h₀ | h₁ <;> rcases hv i with h₀' | h₁'
    · exact (huv i (h₀.trans h₀'.symm)).elim
    · exact ⟨false, (bandDepth_zero false).trans h₀.symm, (bandDepth_zero true).trans h₁'.symm⟩
    · exact ⟨true, (bandDepth_zero true).trans h₁.symm, (bandDepth_zero false).trans h₀'.symm⟩
    · exact (huv i (h₁.trans h₁'.symm)).elim
  choose d hdL hdR using hchoose
  have hne (i : J) : P i ≠ Q i := fun h => (B.pairSlots i).1
    (CutMeshPlanarNormalRoundPartition.circle_midpoint_injective T.cells B.disk B.rim
      (roundPoint_injective h))
  refine ⟨F, d, hF, ?_, ?_, ?_⟩
  · intro i t
    change (F i (t, bandDepth (d i) 0)).val = _ ∧ (F i (t, bandDepth (!(d i)) 0)).val = _
    rw [hdL i, hdR i]
    exact hslots i t
  · intro i t s
    have ha : slotLabel (B.left i) ∈ forestEdges T.mesh removed := by
      rw [(B.pairSlots i).2.1]
      exact i.property
    rw [paired_band_window_fibre T.cells tree (B.left i) (B.right i) (B.pairSlots i).1
      ((B.pairSlots i).2.1.trans (B.pairSlots i).2.2.symm) ha (B.window i).levels t s]
    exact (halfBandDisk_fibre (F i) (d i) (!(d i)) (t, 1) (s, 1)).trans
      ⟨And.left, fun h => ⟨h, Or.inr ⟨rfl, rfl⟩⟩⟩
  · exact capped_sphere_patch_cover P Q w (fun i => (B.window i).positive) hne
      B.chamber B.cap (fun i => (B.capProperties i).2.2.2.1)

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankPatchData
