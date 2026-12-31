/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalNormalizedChamberDisk

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalSourceDiskForestWindow

open Set Metric Topology
open ThinPartFermi (Plane)
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalBandAttachmentFibres
open CutMeshPlanarNormalBandMiddleRim CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalFamilyDiskIncidence
open CutMeshPlanarNormalFiniteDiskAssembly CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalNormalizedChamberDisk CutMeshPlanarNormalNormalizedSectorSource

variable {ι : Type} {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}

/-- The middle interval retains the original forest window parameter
in the completed sector disk. -/
def markedForestWindow (N : NormalizedChamberDisk A g hm)
    (i : ι) (b : Bool) (L : LevelInterval (r i) ≃ₜ QuarterWindow) (t : QuarterWindow) : N.Source :=
  familyBasePoint N.attach (bandMiddleSource F i b (L.symm t))

theorem markedForestWindow_on_rim [Finite ι] (N : NormalizedChamberDisk A g hm)
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (i : ι) (b : Bool) (L : LevelInterval (r i) ≃ₜ QuarterWindow) :
    IsClosedEmbedding (markedForestWindow N i b L) ∧
      ∀ t, (N.disk (markedForestWindow N i b L t)).val ∈ sphere (0 : Plane) 1 := by
  classical
  obtain ⟨_, hi, _⟩ := exists_marked_band_middle_rim F hR hd hr
  letI : Fintype (ChamberSector orders) := Fintype.ofFinite _
  letI compactPatch (j : ChamberSector orders) :
      CompactSpace (NormalizedSectorSource (capped j.1) (g j)) := (N.sectorChart j).symm.compactSpace
  letI : T2Space N.Source := N.disk.isEmbedding.t2Space
  have hbase : Continuous (familyBasePoint N.attach) := continuous_quot_mk.comp continuous_inl
  have hmid : Continuous (bandMiddleSource F i b) :=
    (hi i b).isEmbedding.continuous_iff.mp continuous_id
  have hcont : Continuous (markedForestWindow N i b L) :=
    hbase.comp (hmid.comp L.symm.continuous)
  have hbi := (familyAttachment_incidence N.attach).1
  exact ⟨hcont.isClosedEmbedding (hbi.comp ((hi i b).isEmbedding.injective.comp L.symm.injective)),
    fun t => N.middle_rim i b (L.symm t)⟩

end Bolza.CutMeshPlanarNormalSourceDiskForestWindow
