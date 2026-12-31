/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusNormalizedRadialSide
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorContactsWave44
public import Bolza.CutMeshPlanarNormalSourceDiskForestWindow

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusSlotIncidence

open Set Metric
open PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorContactsWave44
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalBandAttachment
open CutMeshPlanarNormalBandAttachmentFibres CutMeshPlanarNormalBandHalfPatches
open CutMeshPlanarNormalChamberSourceDisk CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalFamilyDiskIncidence CutMeshPlanarNormalFiniteDiskAssembly
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalNormalizedChamberDisk
open CutMeshPlanarNormalNormalizedSectorSource CutMeshPlanarNormalSourceDiskForestWindow
open G4AnnulusNormalizedRadialSide

variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}

theorem radialSide_contact_same (N : NormalizedChamberDisk A g hm)
    (j : ChamberSector orders) (s u t v : unitInterval) :
    radialSide N j u s = radialSide N j v t ↔
      s = t ∧ ((s = 0 ∧ (capped j.1 = false ∨ g j u = g j v)) ∨ (s ≠ 0 ∧ u = v)) := by
  classical
  letI sectorFintype : Fintype (ChamberSector orders) := Fintype.ofFinite _
  letI sectorCompact (k : ChamberSector orders) :
      CompactSpace (NormalizedSectorSource (capped k.1) (g k)) := (N.sectorChart k).symm.compactSpace
  have hi := (familyAttachment_incidence N.attach).2.1 j
  unfold radialSide
  exact ⟨fun h => (normalizedSectorParameter_fibre _ _ _ _ _ _ _).mp (hi h),
    fun h => congrArg (familyPatchPoint N.attach j) ((normalizedSectorParameter_fibre _ _ _ _ _ _ _).mpr h)⟩

theorem radialSide_contact_sector (N : NormalizedChamberDisk A g hm)
    {j k : ChamberSector orders} {s u t v : unitInterval}
    (h : radialSide N j u s = radialSide N k v t) : j = k := by
  classical
  letI sectorFintype : Fintype (ChamberSector orders) := Fintype.ofFinite _
  letI sectorCompact (l : ChamberSector orders) :
      CompactSpace (NormalizedSectorSource (capped l.1) (g l)) := (N.sectorChart l).symm.compactSpace
  by_contra hne
  have hu : radialSide N j u s ∈ range (familyPatchPoint N.attach j) := ⟨_, rfl⟩
  have hv : radialSide N k v t ∈ range (familyPatchPoint N.attach k) := ⟨_, rfl⟩
  exact Set.disjoint_left.mp ((familyAttachment_incidence N.attach).2.2.2 hne) hu (h.symm ▸ hv)

theorem markedForestWindow_ne_radialSide (N : NormalizedChamberDisk A g hm)
    (i : ι) (bit : Bool) (L : LevelInterval (r i) ≃ₜ QuarterWindow) (z : QuarterWindow)
    (j : ChamberSector orders) (u : unitInterval) {s : unitInterval} (hs : s ≠ 1) :
    markedForestWindow N i bit L z ≠ radialSide N j u s := by
  intro h
  exact hs ((normalizedSector_band_contact N j (bandMiddleSource F i bit (L.symm z)) s u).mp h).1

/-- A marked middle point still records its band, half and level in the normalized disk. -/
theorem markedForestWindow_contact (N : NormalizedChamberDisk A g hm)
    {i k : ι} {bit bit' : Bool} {L : LevelInterval (r i) ≃ₜ QuarterWindow}
    {L' : LevelInterval (r k) ≃ₜ QuarterWindow} {z w : QuarterWindow}
    (h : markedForestWindow N i bit L z = markedForestWindow N k bit' L' w) :
    i = k ∧ bit = bit' ∧ (L.symm z).val = (L'.symm w).val := by
  classical
  letI sectorFintype : Fintype (ChamberSector orders) := Fintype.ofFinite _
  letI sectorCompact (l : ChamberSector orders) :
      CompactSpace (NormalizedSectorSource (capped l.1) (g l)) := (N.sectorChart l).symm.compactSpace
  have hb : bandMiddleSource F i bit (L.symm z) = bandMiddleSource F k bit' (L'.symm w) :=
    (familyAttachment_incidence N.attach).1 h
  have hn : (1 : unitInterval) ≠ 0 := fun he =>
    one_ne_zero (congrArg (fun x : unitInterval => x.val) he)
  have he := bandAttachment_off_outer_injective F
    (⟨i, bit, L.symm z, 1⟩ : BandPatches r) ⟨k, bit', L'.symm w, 1⟩ hn hn hb
  exact ⟨congrArg (fun x : BandPatches r => x.1) he,
    congrArg (fun x : BandPatches r => x.2.1) he,
    congrArg (fun x : BandPatches r => x.2.2.1.val) he⟩

end Bolza.G4AnnulusSlotIncidence
