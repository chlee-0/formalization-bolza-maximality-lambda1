/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBandWindowMatch
import all Bolza.CutMeshPlanarNormalActualChamberRim
import all Bolza.CutMeshPlanarNormalRoundPartition
import all Bolza.CutMeshPlanarNormalSecantColors

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalRimSlotCover

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open PaperSkeleton.BersDraft.CutMeshEqualityPantsTreeMarks
open CutMeshPlanarNormalRim CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalMarkedCircle
open CutMeshPlanarNormalSecantColors CutMeshPlanarNormalRoundPartition CutMeshPlanarNormalSlotAngle
open CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalForestWindows CutMeshPlanarNormalCircleChords
open CutMeshPlanarNormalActualChamberRim CutMeshPlanarNormalDiskChambers

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

theorem exists_roundSlot_of_mem_sphere (R : CellRealization K M) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    ∃ (p : RetainedSlot M removed) (t : EdgeDomain), roundSlot R E hE p t = z := by
  obtain ⟨a, ha⟩ := roundPoint_exists_of_mem_sphere hz
  obtain ⟨p, hp, t, h⟩ := fromCircle_on_rim R E hE a
  let s : RetainedSlot M removed := ⟨p, hp⟩
  have he : slotAngle R E hE s t = a :=
    fromCircle_injective R E ((fromCircle_slotAngle R E hE s t).trans h)
  exact ⟨s, t, (roundPoint_slotAngle R E hE s t).symm.trans ((congrArg roundPoint he).trans ha)⟩

/-- The round trace of a band meets only its own two slot occurrences. -/
theorem roundSlot_avoids_other_band (R : CellRealization K M)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p q : RetainedSlot M removed) {r : ℝ} (B : BandWindowMatch R E hE p q r)
    {s : RetainedSlot M removed} (hsp : s ≠ p) (hsq : s ≠ q) (t : EdgeDomain) :
    roundSlot R E hE s t ∉ closedBand (roundPoint (circleMidpoint R E hE p))
      (roundPoint (circleMidpoint R E hE q)) B.width := by
  intro h
  obtain ⟨w, u, hw, h₀, h₁, hu⟩ := exists_band_open_slot_parameter R E hE p q B
    (roundSlot_mem_sphere R E hE s t) h
  have he := roundSlot_eq_cutSide R E hE w s _ _ hu
  have hws : w = s := Subtype.ext (cutSide_open_disjoint R w.property h₀ h₁ t he)
  rcases hw with hwp | hwq
  · exact hsp (hws.symm.trans hwp)
  · exact hsq (hws.symm.trans hwq)

end Bolza.CutMeshPlanarNormalRimSlotCover
