/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalAllChamberArcs
public import Bolza.CutMeshPlanarNormalFiniteDiskAssembly
public import Bolza.CutMeshPlanarNormalSectorSourceRim

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalChamberSourceDisk

open Set Metric
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalBandAttachment
open CutMeshPlanarNormalBandAttachmentFibres CutMeshPlanarNormalChamberRunPasting
open CutMeshPlanarNormalChamberSectorOrder CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalFiniteDiskAssembly CutMeshPlanarNormalFiniteDiskCharts
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalSectorIntervals
open CutMeshPlanarNormalSectorSourceCoordinates CutMeshPlanarNormalSphereCapInversion

variable {ι : Type} {p q : ι → ℂ} {r : ι → ℝ}

abbrev ChamberOrders
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (hr : ∀ i, 0 < r i) :=
  ∀ s : ChamberIndex p q r,
    ChamberSectorOrder (closure (strictChamber p q r s.val)) (chamberMiddleEnds F hr s.val)

variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}

abbrev ChamberSector (orders : ChamberOrders F hr) :=
  Σ s : ChamberIndex p q r, Fin ((orders s).marks.length + 1)

abbrev sectorAngleInterval (orders : ChamberOrders F hr) (j : ChamberSector orders) :=
  ↥(sectorInterval (orders j.1).marks j.2)

/-- The common source disk for all chamber sectors, before the final
comparison with the original marked tree cut. The base arc and outer
patch arc use the same unit interval parameter. -/
structure ChamberSourceDisk
    (hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1)
    (orders : ChamberOrders F hr) (capped : ChamberIndex p q r → Bool) where
  bandChart : BandAttachment F ≃ₜ Disk
  sectorChart : ∀ j : ChamberSector orders, SectorSource (capped j.1) ≃ₜ Disk
  attach : DiskAttachingFamily bandChart sectorChart
  disk : FamilyAttachment attach ≃ₜ Disk
  angleChart : ∀ j, unitInterval ≃ₜ sectorAngleInterval orders j
  angleChart_val : ∀ j t, (angleChart j t).val =
    Path.segment ((orders j.1).marks.cuts j.2.castSucc) ((orders j.1).marks.cuts j.2.succ) t
  outer : ∀ j t, attach.patchArc j t = sectorOuter (capped j.1) t
  projection : ∀ j t, attachedBandMap F hR (attach.baseArc j t) =
    includeComplex ((orders j.1).chart (circlePoint (angleChart j t).val)).val
  base_rim : ∀ x, (disk (familyBasePoint attach x)).val ∈ sphere (0 : Plane) 1 ↔
    (bandChart x).val ∈ sphere (0 : Plane) 1 ∧ ∀ j, x ∉ attach.baseArc j '' openParameters
  patch_rim : ∀ j (x : SectorSource (capped j.1)),
    (disk (familyPatchPoint attach j x)).val ∈ sphere (0 : Plane) 1 ↔
      x.val ∈ frontier (sectorSourceBody (capped j.1)) ∧
        x ∉ sectorOuter (capped j.1) '' openParameters
  middle_rim : ∀ i b t,
    (disk (familyBasePoint attach (bandMiddleSource F i b t))).val ∈ sphere (0 : Plane) 1

variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}

abbrev ChamberSourceDisk.Source (A : ChamberSourceDisk hR orders capped) := FamilyAttachment A.attach

abbrev ChamberSourceDisk.bandPoint (A : ChamberSourceDisk hR orders capped)
    (x : BandAttachment F) : A.Source := familyBasePoint A.attach x

abbrev ChamberSourceDisk.sectorPoint (A : ChamberSourceDisk hR orders capped)
    (j : ChamberSector orders) (x : SectorSource (capped j.1)) : A.Source :=
  familyPatchPoint A.attach j x

/-- The two coordinates of an attaching point agree in the source. -/
theorem ChamberSourceDisk.attach_outer (A : ChamberSourceDisk hR orders capped)
    (j : ChamberSector orders) (t : unitInterval) :
    A.bandPoint (A.attach.baseArc j t) = A.sectorPoint j (sectorOuter (capped j.1) t) := by
  rw [← A.outer j t]
  exact Quot.sound ⟨(j, t), rfl, rfl⟩

end Bolza.CutMeshPlanarNormalChamberSourceDisk
