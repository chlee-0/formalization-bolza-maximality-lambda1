/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusSectorRimProjection
public import Bolza.CutMeshPlanarNormalSlotAngle
import all Bolza.CutMeshPlanarNormalRoundPartition

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusSectorTreeCutRim

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalBandSourceDisk CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalCircleChords CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalFiniteDiskCharts CutMeshPlanarNormalForestWindows
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalMarkedCircle
open CutMeshPlanarNormalRim CutMeshPlanarNormalSlotAngle
open CutMeshPlanarNormalRoundPartition
open G4AnnulusBandRimRetraction G4AnnulusSectorRimProjection

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}
variable {R : CellRealization K M} {E : TreeCut R removed ≃ₜ Disk}
variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}

/-- The round rim coordinate after retracting the sector's band sides. -/
def sectorRoundRim (A : ChamberSourceDisk hR orders capped)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (j : ChamberSector orders) (u : unitInterval) : Circle :=
  ⟨(bandRetraction F (A.attach.baseArc j u)).val, (sectorBandRetraction_cases A hlevel j u).1⟩

/-- Pull the retracted sector arc back to the original tree-cut rim. -/
def sectorTreeCutRim (R : CellRealization K M) (E : TreeCut R removed ≃ₜ Disk)
    (A : ChamberSourceDisk hR orders capped)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (j : ChamberSector orders) (u : unitInterval) : TreeCut R removed :=
  fromCircle R E ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm
    (sectorRoundRim A hlevel j u))

theorem sectorTreeCutRim_continuous (A : ChamberSourceDisk hR orders capped)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (j : ChamberSector orders) : Continuous (sectorTreeCutRim R E A hlevel j) := by
  have h : Continuous (sectorRoundRim A hlevel j) :=
    (continuous_subtypeVal.comp ((bandRetraction_continuous F).comp (A.attach.base_continuous j))).subtype_mk _
  exact (fromCircle_continuous R E).comp
    ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm.continuous.comp h)

theorem sectorTreeCutRim_mem (hE : ∀ z : TreeCut R removed,
    (E z).val ∈ sphere (0 : Plane) 1 ↔ z ∈ retainedRim R removed)
    (A : ChamberSourceDisk hR orders capped)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (j : ChamberSector orders) (u : unitInterval) :
    sectorTreeCutRim R E A hlevel j u ∈ retainedRim R removed :=
  fromCircle_on_rim R E hE _

theorem sectorTreeCutRim_slot_iff
    (hE : ∀ z : TreeCut R removed, (E z).val ∈ sphere (0 : Plane) 1 ↔ z ∈ retainedRim R removed)
    (A : ChamberSourceDisk hR orders capped)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (j : ChamberSector orders) (u : unitInterval)
    (p₀ : RetainedSlot M removed) (s : EdgeDomain) :
    sectorTreeCutRim R E A hlevel j u = cutSide R removed p₀.val s ↔
      (bandRetraction F (A.attach.baseArc j u)).val = roundSlot R E hE p₀ s := by
  let C := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  let θ := C.symm (sectorRoundRim A hlevel j u)
  have hθ : roundPoint θ = (bandRetraction F (A.attach.baseArc j u)).val :=
    congrArg (fun z : Circle => z.val) (C.apply_symm_apply _)
  have hcut : sectorTreeCutRim R E A hlevel j u = fromCircle R E θ := rfl
  rw [hcut, ← fromCircle_slotAngle R E hE p₀ s, ← roundPoint_slotAngle R E hE p₀ s, ← hθ]
  exact ⟨fun h => congrArg roundPoint (fromCircle_injective R E h),
    fun h => congrArg (fromCircle R E) (roundPoint_injective h)⟩

end Bolza.G4AnnulusSectorTreeCutRim
