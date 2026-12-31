/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusSectorOriginalGap
public import Bolza.G4AnnulusSlotEndpointContact
public import Bolza.G4AnnulusSectorTurn

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusCappedSectorOriginalGap

open Set Metric Topology Function
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalBandSourceDisk
open CutMeshPlanarNormalBridgeParameters CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalChamberSourceDisk CutMeshPlanarNormalChordLine
open CutMeshPlanarNormalCuffAngularLength CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalEndpoint CutMeshPlanarNormalFiniteDiskCharts
open CutMeshPlanarNormalForestWindows CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalRim
open CutMeshPlanarNormalNormalizedChamberDisk
open G4AnnulusBandRimRetraction G4AnnulusNormalizedRadialSide G4AnnulusSectorOriginalGap
open G4AnnulusSectorTreeCutRim G4AnnulusSectorTurn G4AnnulusSlotEndpointContact

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}
variable {R : CellRealization K M} {E : TreeCut R removed ≃ₜ Disk}
variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}
variable {I : Type} [Fintype I] [Nonempty I]

/-- If the original marks have been placed on the retracted sector
arc, contact of two compressed inner points gives equality of their
original endpoint classes. The cuff readout is local to that sector. -/
theorem cappedSector_contact_original_endPoint_eq (N : NormalizedChamberDisk A g hm)
    (D : DualTree M Finset.univ removed)
    (hE : ∀ z : TreeCut R removed, (E z).val ∈ sphere (0 : Plane) 1 ↔ z ∈ retainedRim R removed)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (hd : Pairwise fun i k => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p k) (q k) (r k)))
    (j : ChamberSector orders) (hj : capped j.1 = true)
    (a d : I → unitInterval) (had : ∀ i, a i < d i)
    (hg : g j = cuffAngle a d had ∘ sectorTurn (orders j.1).marks j.2 ∘ A.angleChart j)
    (hforest : ∀ s : RetainedSlot M removed, slotLabel s ∈ forestEdges M removed →
      ∃ (i : ι) (bit : Bool) (t : LevelInterval (r i)), t ∈ bandLevelInterior (r i) ∧
        (outerBandPoint F i bit t).val = roundSlot R E hE s midpoint)
    (hcuff : ∀ s : RetainedSlot M removed, slotLabel s ∉ forestEdges M removed →
      ∀ t, (bandRetraction F (A.attach.baseArc j t)).val = roundSlot R E hE s midpoint →
        ∃ i, (sectorTurn (orders j.1).marks j.2 ∘ A.angleChart j) t ∈ Ioo (a i) (d i))
    {u w : unitInterval} (huw : u ≤ w)
    (hcontact : radialSide N j u 0 = radialSide N j w 0)
    (x y : RimEnd M removed)
    (hx : sectorTreeCutRim R E A hlevel j u = endPoint R x)
    (hy : sectorTreeCutRim R E A hlevel j w = endPoint R y) :
    endPoint R x = endPoint R y := by
  rcases eq_or_lt_of_le huw with he | hlt
  · rw [he] at hx
    exact hx.symm.trans hy
  let θ := sectorTurn (orders j.1).marks j.2 ∘ A.angleChart j
  have hmono : StrictMono θ :=
    sectorTurn_affineChart_strictMono (orders j.1).marks j.2 (A.angleChart j) (A.angleChart_val j)
  have hgap := (capped_innerSlot_contact_iff N j hj a d had θ hg u w (hmono hlt)).mp hcontact
  refine sectorGap_original_endPoint_eq D hE A hlevel hd j hlt.le hforest ?_ x y hx hy
  intro s hs t ht he
  obtain ⟨i, hi⟩ := hcuff s hs t he
  rcases hgap i with h | h
  · exact hi.2.not_ge (h.trans (hmono.monotone ht.1))
  · exact hi.1.not_ge ((hmono.monotone ht.2).trans h)

end Bolza.G4AnnulusCappedSectorOriginalGap
