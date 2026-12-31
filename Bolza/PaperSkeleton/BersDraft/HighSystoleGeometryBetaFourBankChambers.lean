/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalLabelledChamberCaps
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankEuler
import Bolza.CutMeshPlanarNormalActualStrips
import Bolza.CutMeshPlanarNormalBandPlacement
import Bolza.CutMeshPlanarNormalBandSlices
import Bolza.CutMeshPlanarNormalForestChords
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsTreeDisk
import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankChambers

open Set Metric Topology Model Geodesics
open ThinPartFermi (Plane)
open CutMeshCellRealization CutMeshDualTree CutMeshEqualityPantsDisk CutMeshEqualityPantsForest
open CutMeshEqualityPantsArcAttachment (Disk)
open CutMeshEqualityPantsTreeDisk
open TorusTwoHoledCutPieces (boundaryCount)
open TorusTwoHoledCutMeshCore HighSystoleGeometryBetaFourBankEuler
open CutMeshPlanarNormalRim CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalMarkedCircle
open CutMeshPlanarNormalCircleChords CutMeshPlanarNormalRoundPartition
open CutMeshPlanarNormalActualStrips CutMeshPlanarNormalBandPlacement CutMeshPlanarNormalBandSlices
open CutMeshPlanarNormalForestChords CutMeshPlanarNormalChordLine CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalWholeCuffChambers
open CutMeshPlanarNormalLabelledChamberCaps

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val}
variable {D : Pieces c₀ α} {k : Fin D.count}

/-- Retained nonboundary edge labels of the chosen dual-tree disk. -/
abbrev ForestLabel (T : PieceMesh D k) (removed : Finset (Fin T.e)) :=
  {a : Fin T.e // a ∈ forestEdges T.mesh removed}

/-- A marked disk, disjoint bands around its retained sewing pairs,
and a convex cap for each original boundary cycle. -/
structure FourBankChambers (T : PieceMesh D k) (removed : Finset (Fin T.e)) where
  disk : TreeCut T.cells removed ≃ₜ Disk
  rim : ∀ x : TreeCut T.cells removed, (disk x).val ∈ sphere (0 : Plane) 1 ↔
    x ∈ retainedRim T.cells removed
  left : ForestLabel T removed → RetainedSlot T.mesh removed
  right : ForestLabel T removed → RetainedSlot T.mesh removed
  pairSlots : ∀ i, left i ≠ right i ∧ slotLabel (left i) = i.val ∧ slotLabel (right i) = i.val
  width : ForestLabel T removed → ℝ
  window : ∀ i, BandWindowMatch T.cells disk rim (left i) (right i) (width i)
  bandsDisjoint : let m := roundPoint ∘ circleMidpoint T.cells disk rim
    Pairwise fun i j => Disjoint
      (closedBand (m (left i)) (m (right i)) (window i).width)
      (closedBand (m (left j)) (m (right j)) (window j).width)
  chamber : Fin (boundaryCount D.incident k) ↪ (ForestLabel T removed → Bool)
  shrink : Fin (boundaryCount D.incident k) → ℂ ≃ₜ ℂ
  cap : Fin (boundaryCount D.incident k) → Set ℂ
  capsDisjoint : Pairwise fun i j => Disjoint (cap i) (cap j)
  capProperties : ∀ i,
    let m := roundPoint ∘ circleMidpoint T.cells disk rim
    let C := closure (strictChamber (m ∘ left) (m ∘ right) (fun j => (window j).width) (chamber i))
    IsCompact (cap i) ∧ Convex ℝ (cap i) ∧ (interior (cap i)).Nonempty ∧
      cap i ⊆ interior C ∧ shrink i '' C = cap i ∧
      shrink i '' frontier C = frontier (cap i) ∧
      shrink i '' roundCuff T.cells disk rim i ⊆ frontier (cap i)

/-- The bank cycles lie on different forest chambers of the same
marked disk. The chosen caps retain the labels of those chambers. -/
theorem exists_four_bank_chambers (T : PieceMesh D k) {removed : Finset (Fin T.e)}
    (tree : DualTree T.mesh Finset.univ removed) (hb : boundaryCount D.incident k = 4) :
    Nonempty (FourBankChambers T removed) := by
  classical
  have hEuler := capped_euler_eq_two T hb
  obtain ⟨E, hE⟩ := exists_treeCut_disk T.cells tree
  obtain ⟨p, q, hpq⟩ := exists_forest_slot_choices T.mesh removed
  let J := ForestLabel T removed
  let m := roundPoint ∘ circleMidpoint T.cells E hE
  have hne (i : J) : m (p i) ≠ m (q i) := fun h =>
    (hpq i).1 (circle_midpoint_injective T.cells E hE (roundPoint_injective h))
  have hpn (i : J) : ‖m (p i)‖ = 1 := roundPoint_norm _
  have hqn (i : J) : ‖m (q i)‖ = 1 := roundPoint_norm _
  obtain ⟨r, hr, hdis⟩ := exists_disjoint_closed_bands (m ∘ p) (m ∘ q) hpn hqn hne
    (disjoint_forest_chords T.cells tree hEuler E hE p q hpq)
  choose s hs hslice using fun i => exists_width_open_slices (hpn i) (hqn i) (hne i)
  let w (i : J) := min (r i) (s i)
  have hmatch (i : J) : Nonempty (BandWindowMatch T.cells E hE (p i) (q i) (w i)) := by
    apply exists_band_window_match T.cells tree hEuler E hE (p i) (q i)
      (hpq i).1 ((hpq i).2.1.trans (hpq i).2.2.symm)
    · rw [(hpq i).2.1]
      exact i.property
    · exact lt_min (hr i) (hs i)
    · intro t ht
      exact hslice i t ((abs_le.mpr ht).trans (min_le_right _ _))
  let B (i : J) := Classical.choice (hmatch i)
  have hsub (i : J) : closedBand (m (p i)) (m (q i)) (B i).width ⊆
      closedBand (m (p i)) (m (q i)) (r i) := by
    intro z hz
    exact ⟨hz.1, hz.2.trans ((B i).le_width.trans (min_le_left _ _))⟩
  obtain ⟨L, F, C, hC, hcap⟩ :=
    exists_labelled_caps_inside_chambers T.cells tree hEuler E hE p q hpq w B
  exact ⟨⟨E, hE, p, q, hpq, w, B, fun i j hij => (hdis hij).mono (hsub i) (hsub j),
    L, F, C, hC, hcap⟩⟩

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankChambers
