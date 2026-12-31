/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusSectorTreeCutRim
public import Bolza.G4AnnulusTreeCutGapReadout

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusSectorOriginalGap

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalBandSourceDisk
open CutMeshPlanarNormalBridgeParameters CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalChamberSourceDisk CutMeshPlanarNormalChordLine
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalEndpoint
open CutMeshPlanarNormalFiniteDiskCharts CutMeshPlanarNormalForestWindows
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalRim
open G4AnnulusBandRimRetraction G4AnnulusSectorRimProjection G4AnnulusSectorTreeCutRim
open G4AnnulusTreeCutGapReadout G4AnnulusTreeCutHalfSlots

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}
variable {R : CellRealization K M} {E : TreeCut R removed ≃ₜ Disk}
variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}

/-- A forest midpoint read on its matched open level cannot occur in
any projected sector arc. -/
theorem sectorTreeCutRim_ne_forestMidpoint
    (hE : ∀ z : TreeCut R removed, (E z).val ∈ sphere (0 : Plane) 1 ↔ z ∈ retainedRim R removed)
    (A : ChamberSourceDisk hR orders capped)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (hd : Pairwise fun i k => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p k) (q k) (r k)))
    (j : ChamberSector orders) (u : unitInterval) (s : RetainedSlot M removed)
    (i : ι) (bit : Bool) (t : LevelInterval (r i)) (ht : t ∈ bandLevelInterior (r i))
    (hmid : (outerBandPoint F i bit t).val = roundSlot R E hE s midpoint) :
    sectorTreeCutRim R E A hlevel j u ≠ cutSide R removed s.val midpoint := by
  intro h
  have he := (sectorTreeCutRim_slot_iff hE A hlevel j u s midpoint).mp h
  exact sectorBandRetraction_avoids_open_band A hlevel hd j u i bit t ht
    (Subtype.ext (he.trans hmid.symm))

/-- Once a sector interval is read on the original rim, its two marked
ends carry the same original endpoint class if it crosses no cuff
midpoint. Matched forest midpoints are already excluded by incidence. -/
theorem sectorGap_original_endPoint_eq
    (D : DualTree M Finset.univ removed)
    (hE : ∀ z : TreeCut R removed, (E z).val ∈ sphere (0 : Plane) 1 ↔ z ∈ retainedRim R removed)
    (A : ChamberSourceDisk hR orders capped)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (hd : Pairwise fun i k => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p k) (q k) (r k)))
    (j : ChamberSector orders) {u w : unitInterval} (huw : u ≤ w)
    (hforest : ∀ s : RetainedSlot M removed, slotLabel s ∈ forestEdges M removed →
      ∃ (i : ι) (bit : Bool) (t : LevelInterval (r i)), t ∈ bandLevelInterior (r i) ∧
        (outerBandPoint F i bit t).val = roundSlot R E hE s midpoint)
    (hother : ∀ s : RetainedSlot M removed, slotLabel s ∉ forestEdges M removed →
      ∀ t ∈ Icc u w, (bandRetraction F (A.attach.baseArc j t)).val ≠ roundSlot R E hE s midpoint)
    (x y : RimEnd M removed)
    (hx : sectorTreeCutRim R E A hlevel j u = endPoint R x)
    (hy : sectorTreeCutRim R E A hlevel j w = endPoint R y) :
    endPoint R x = endPoint R y := by
  let f := sectorTreeCutRim R E A hlevel j
  let P := f '' Icc u w
  letI cutT2 : T2Space (TreeCut R removed) := E.isEmbedding.t2Space
  have hp : IsPreconnected P := isPreconnected_Icc.image f
    (sectorTreeCutRim_continuous A hlevel j).continuousOn
  have hRim : P ⊆ retainedRim R removed := by
    rintro _ ⟨t, _, rfl⟩
    exact sectorTreeCutRim_mem hE A hlevel j t
  have hoff : ∀ z ∈ P, z ∉ slotMidpoints R removed := by
    rintro _ ⟨t, ht, rfl⟩ ⟨s, he⟩
    by_cases h : slotLabel s ∈ forestEdges M removed
    · obtain ⟨i, bit, l, hl, hmatch⟩ := hforest s h
      exact sectorTreeCutRim_ne_forestMidpoint hE A hlevel hd j t s i bit l hl hmatch he.symm
    · exact hother s h t ht ((sectorTreeCutRim_slot_iff hE A hlevel j t s midpoint).mp he.symm)
  have hleft : endPoint R x ∈ P := ⟨u, ⟨le_rfl, huw⟩, hx⟩
  have hright : endPoint R y ∈ P := ⟨w, ⟨huw, le_rfl⟩, hy⟩
  exact treeCut_endpoint_of_preconnected_gap D hp hRim hoff hleft hright
    (endPoint_mem_halfSlot R x) (endPoint_mem_halfSlot R y)

end Bolza.G4AnnulusSectorOriginalGap
