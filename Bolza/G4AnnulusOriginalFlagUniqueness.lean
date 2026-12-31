/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusSectorRimUnique
public import Bolza.G4AnnulusSectorTreeCutRim
public import Bolza.CutMeshPlanarNormalRimEndpoints
import all Bolza.CutMeshPlanarNormalActualChamberRim

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusOriginalFlagUniqueness

open Set Metric Topology Convexity
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open CutMeshPlanarNormalActualChamberRim CutMeshPlanarNormalAllChamberArcs
open CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalChamberSourceDisk CutMeshPlanarNormalChordLine
open CutMeshPlanarNormalCircleChords CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalEndpoint CutMeshPlanarNormalForestWindows CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalMarkedCircle CutMeshPlanarNormalRim
open G4AnnulusSectorRimUnique G4AnnulusSectorTreeCutRim

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}
variable {R : CellRealization K M} {E : TreeCut R removed ≃ₜ Disk}
variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}

/-- Once two flags have been placed on the retracted sector arcs,
an original cut-point equality determines the full sector parameter. -/
theorem equal_original_flags_same_sector_parameter
    (hE : ∀ z : TreeCut R removed, (E z).val ∈ sphere (0 : Plane) 1 ↔ z ∈ retainedRim R removed)
    (A : ChamberSourceDisk hR orders capped)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (left right : ι → RetainedSlot M removed) (width : ι → ℝ)
    (B : ∀ i, BandWindowMatch R E hE (left i) (right i) (width i))
    (hp : ∀ i, p i = roundPoint (circleMidpoint R E hE (left i)))
    (hq : ∀ i, q i = roundPoint (circleMidpoint R E hE (right i)))
    (hw : ∀ i, r i = (B i).width)
    {x y : RimEnd M removed} {j k : ChamberSector orders} {u w : unitInterval}
    (hx : sectorTreeCutRim R E A hlevel j u = endPoint R x)
    (hy : sectorTreeCutRim R E A hlevel k w = endPoint R y)
    (he : endPoint R x = endPoint R y) : j = k ∧ u = w := by
  let z := roundSlot R E hE x.1 (StdSimplex.single x.2)
  have hz : z ∈ sphere (0 : ℂ) 1 := roundSlot_mem_sphere R E hE x.1 _
  have hband (i : ι) : z ∉ closedBand (p i) (q i) (r i) := by
    rw [hp i, hq i, hw i]
    intro h
    exact (round_rimEnd_outside_bands R E hE left right width B x).2
      (mem_iUnion.mpr ⟨i, h⟩)
  exact sector_retraction_unique_off_bands A hlevel hz hband
    ((sectorTreeCutRim_slot_iff hE A hlevel j u x.1 (StdSimplex.single x.2)).mp hx)
    ((sectorTreeCutRim_slot_iff hE A hlevel k w x.1 (StdSimplex.single x.2)).mp (hy.trans he.symm))

end Bolza.G4AnnulusOriginalFlagUniqueness
