/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBandPatchMap
public import Bolza.CutMeshPlanarNormalOpenSewingFibres
public import Bolza.CutMeshPlanarNormalBandSideLabels
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalActualBandFibre

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsZip
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval PaperSkeleton.BersDraft.CutMeshEqualityPantsTreeMarks
open CutMeshPlanarNormalRim CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalMarkedCircle
open CutMeshPlanarNormalForestWindows CutMeshPlanarNormalCircleChords CutMeshPlanarNormalChordLine
open CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalBandSideLabels
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalBandDepth CutMeshPlanarNormalBandPatchMap
open CutMeshPlanarNormalOpenSewingFibres

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

private theorem quarter_open (u : QuarterWindow) :
    windowParameter u ≠ 0 ∧ windowParameter u ≠ 1 := by
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    change u.val = (0 : ℝ) at h'
    have hlo := u.property.1
    norm_num [h'] at hlo
  · intro h
    have h' := congrArg Subtype.val h
    change u.val = (1 : ℝ) at h'
    have hhi := u.property.2
    norm_num [h'] at hhi

/-- Transverse levels agree exactly when the original normalized open
slot points belong to the same forest quotient fibre. -/
theorem paired_band_window_fibre (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (p q : RetainedSlot M removed) (hpq : p ≠ q) (he : slotLabel p = slotLabel q)
    (ha : slotLabel p ∈ forestEdges M removed)
    {r : ℝ} (L : LevelInterval r ≃ₜ QuarterWindow) (t s : LevelInterval r) :
    Quot.mk (forestIdentification R removed)
      (cutSide R removed p.val (edgeInterval.symm (windowParameter (L t)))) =
    Quot.mk (forestIdentification R removed)
      (cutSide R removed q.val (edgeInterval.symm (windowParameter (L s)))) ↔ t = s := by
  let u := windowParameter (L t)
  let v₀ := windowParameter (L s)
  have hu := quarter_open (L t)
  have hv := quarter_open (L s)
  change Quot.mk (forestIdentification R removed) (cutSide R removed p.val (edgeInterval.symm u)) =
    Quot.mk (forestIdentification R removed) (cutSide R removed q.val (edgeInterval.symm v₀)) ↔ t = s
  rw [paired_open_fibre_iff R D p q hpq he ha hu.1 hu.2]
  constructor
  · rintro (h | h)
    · have hqp := cutSide_open_disjoint R q.property hv.1 hv.2 (edgeInterval.symm u) h
      exact (hpq (Subtype.ext hqp.symm)).elim
    · have hev : v₀ = u := edgeInterval.symm.injective ((cutSide_closedEmbedding R D q.val).injective h)
      have hv' := congrArg (fun t : unitInterval => t.val) hev.symm
      change (L t).val = (L s).val at hv'
      exact L.injective (Subtype.ext hv')
  · rintro rfl
    exact Or.inr rfl

/-- Match both outside sides of the half-band rectangles to the
actual cut-rim traces. Their inner sides have precisely the original
forest sewing fibres at the common window parameter. -/
theorem exists_actual_halfBand_match (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p q : RetainedSlot M removed) (hpq : p ≠ q) (he : slotLabel p = slotLabel q)
    (ha : slotLabel p ∈ forestEdges M removed) {r : ℝ} (B : BandWindowMatch R E hE p q r) :
    let P := roundPoint (circleMidpoint R E hE p)
    let Q := roundPoint (circleMidpoint R E hE q)
    ∃ (F : (LevelInterval B.width × unitInterval) ≃ₜ ↥(closedBand P Q B.width)) (d : Bool),
      (∀ t u, (F (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1) ∧
      (∀ t,
        (halfBandDisk F d (t, 0)).val = roundSlot R E hE p (edgeInterval.symm (B.leftParam t)) ∧
        (halfBandDisk F (!d) (t, 0)).val = roundSlot R E hE q (edgeInterval.symm (B.rightParam t))) ∧
      ∀ t s, halfBandDisk F d (t, 1) = halfBandDisk F (!d) (s, 1) ↔
        Quot.mk (forestIdentification R removed)
          (cutSide R removed p.val (edgeInterval.symm (windowParameter (B.levels t)))) =
        Quot.mk (forestIdentification R removed)
          (cutSide R removed q.val (edgeInterval.symm (windowParameter (B.levels s)))) := by
  obtain ⟨F, hF, u, w, hu, hw, hne, hslots⟩ :=
    exists_slot_labelled_band_rectangle R E hE p q B
  have hchoose : ∃ d : Bool, bandDepth d 0 = u ∧ bandDepth (!d) 0 = w := by
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
    · exact (hne rfl).elim
    · exact ⟨false, bandDepth_zero false, bandDepth_zero true⟩
    · exact ⟨true, bandDepth_zero true, bandDepth_zero false⟩
    · exact (hne rfl).elim
  obtain ⟨d, hd, hd'⟩ := hchoose
  refine ⟨F, d, fun t v => (hF t v).2, ?_, fun t s => ?_⟩
  · intro t
    change (F (t, bandDepth d 0)).val = _ ∧ (F (t, bandDepth (!d) 0)).val = _
    rw [hd, hd']
    exact hslots t
  · rw [paired_band_window_fibre R D p q hpq he ha B.levels t s]
    exact (halfBandDisk_fibre F d (!d) (t, 1) (s, 1)).trans
      ⟨And.left, fun h => ⟨h, Or.inr ⟨rfl, rfl⟩⟩⟩

end Bolza.CutMeshPlanarNormalActualBandFibre
