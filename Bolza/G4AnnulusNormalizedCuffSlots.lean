/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusChamberCuffAngles
public import Bolza.G4AnnulusCuffCompressionFamily
public import Bolza.CutMeshPlanarNormalNormalizedChamberDisk
import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusNormalizedCuffSlots

open Set Metric Function Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalRim CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalForestWindows
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalWholeCuffChambers CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalCuffAngularLength CutMeshPlanarNormalFiniteDiskAssembly
open CutMeshPlanarNormalNormalizedChamberDisk CutMeshPlanarNormalNormalizedSectorSource
open G4AnnulusChamberCuffAngles G4AnnulusCuffCompressionFamily G4AnnulusSectorTurn

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}
variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {hr : ∀ i, 0 < r i}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}

/-- One normalized disk carries the closed slots of every cuff.
On a labelled chamber, the angular map is the same cumulative cuff
compression on every sector. Each slot keeps its original parameter. -/
theorem exists_normalized_cuff_slots
    (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ z : TreeCut R removed, (E z).val ∈ sphere (0 : Plane) 1 ↔ z ∈ retainedRim R removed)
    (A : ChamberSourceDisk hR orders capped) (label : Fin b ↪ ChamberIndex p q r)
    (hfront : ∀ c, roundCuff R E hE c ⊆ frontier (closure (strictChamber p q r (label c).val)))
    (hcap : ∀ c, capped (label c) = true) :
    ∃ (g : ChamberSector orders → unitInterval → unitInterval) (_ : ∀ j, Continuous (g j))
      (hm : ∀ j, Monotone (g j)) (N : NormalizedChamberDisk A g hm),
      ∀ c : Fin b,
        let I := Fin ((M.cycle c).length + 1)
        let O := orders (label c)
        ∃ (slot : I → RetainedSlot M removed) (sector : I → Fin (O.marks.length + 1))
          (u : I → unitInterval → unitInterval) (a d : I → unitInterval) (had : ∀ i, a i < d i),
          (∀ k, g ⟨label c, k⟩ = cuffAngle a d had ∘ sectorTurn O.marks k ∘ A.angleChart ⟨label c, k⟩) ∧
          ∀ i,
            let j : ChamberSector orders := ⟨label c, sector i⟩
            let arc := fun t => familyPatchPoint N.attach j
              (normalizedSectorParameter (g j) (hm j) (capped j.1) 0 (u i t))
            slotLabel (slot i) = (M.cycle c).edge i ∧
            range (sectorTurn O.marks j.2 ∘ A.angleChart j ∘ u i) = Icc (a i) (d i) ∧
            (∀ t, (O.chart (circlePoint (A.angleChart j (u i t)).val)).val =
              roundSlot R E hE (slot i) (edgeInterval.symm t)) ∧
            IsClosedEmbedding arc ∧ ∀ t, (N.disk (arc t)).val ∈ sphere (0 : Plane) 1 := by
  classical
  have hcuff (c : Fin b) := exists_cuff_angles_on_chamber_chart R D E hE A (label c) c (hfront c)
  choose slot sector u a d had _ hslot using hcuff
  let cuff (c : Fin b) := cuffAngle (a c) (d c) (had c)
  let angle (j : ChamberSector orders) := sectorTurn (orders j.1).marks j.2 ∘ A.angleChart j
  let compress := chamberCompression label cuff
  let g (j : ChamberSector orders) := compress j.1 ∘ angle j
  have hc (s : ChamberIndex p q r) : Continuous (compress s) ∧ Monotone (compress s) :=
    chamberCompression_continuous_monotone label cuff
      (fun c => ⟨cuffAngle_continuous (a c) (d c) (had c), cuffAngle_monotone (a c) (d c) (had c)⟩) s
  have hg (j : ChamberSector orders) : Continuous (g j) :=
    (hc j.1).1.comp ((sectorTurn_continuous (orders j.1).marks j.2).comp (A.angleChart j).continuous)
  have hm (j : ChamberSector orders) : Monotone (g j) :=
    (hc j.1).2.comp (sectorTurn_affineChart_strictMono (orders j.1).marks j.2
      (A.angleChart j) (A.angleChart_val j)).monotone
  obtain ⟨N⟩ := exists_normalizedChamberDisk A g hg hm
  refine ⟨g, hg, hm, N, ?_⟩
  intro c
  have hrestrict (k : Fin ((orders (label c)).marks.length + 1)) :
      g ⟨label c, k⟩ = cuff c ∘ angle ⟨label c, k⟩ := by
    change chamberCompression label cuff (label c) ∘ angle ⟨label c, k⟩ = _
    rw [chamberCompression_label]
  refine ⟨slot c, sector c, u c, a c, d c, had c, hrestrict, ?_⟩
  intro i
  have hs := hslot c i
  have hinj : Injective (g ⟨label c, sector c i⟩ ∘ u c i) := by
    rw [hrestrict]
    exact hs.2.2.1
  exact ⟨hs.1, hs.2.2.2.1, hs.2.2.2.2,
    N.cuffSlot_arc ⟨label c, sector c i⟩ (hcap c) (hg _) (u c i) hs.2.1 hinj⟩

end Bolza.G4AnnulusNormalizedCuffSlots
