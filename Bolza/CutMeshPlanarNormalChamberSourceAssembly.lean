/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalChamberSourceDisk
public import Bolza.CutMeshPlanarNormalBandMiddleRim
import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalChamberSourceAssembly

open Set Metric Topology
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalBandAttachment
open CutMeshPlanarNormalBandMiddleRim CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalFiniteDiskAssembly CutMeshPlanarNormalFiniteDiskCharts
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalSectorIntervals
open CutMeshPlanarNormalSectorSourceCoordinates CutMeshPlanarNormalSectorSourceRim

variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}

/-- The normalized open parameters are exactly inside their real
sector interval, even on a full turn. -/
theorem sector_interval_chart_open {S : Set UnitAddCircle}
    (M : PaperSkeleton.BersDraft.CutMeshExistPeriodMarks.PeriodMarks S) (i : Fin (M.length + 1))
    (e : unitInterval ≃ₜ ↥(sectorInterval M i))
    (he : ∀ t, (e t).val = Path.segment (M.cuts i.castSucc) (M.cuts i.succ) t)
    {t : unitInterval} (ht : t ∈ openParameters) :
    (e t).val ∈ Ioo (M.cuts i.castSucc) (M.cuts i.succ) := by
  have h0 := (he 0).trans (Path.source _)
  have h1 := (he 1).trans (Path.target _)
  refine ⟨lt_of_le_of_ne (e t).property.1 ?_, lt_of_le_of_ne (e t).property.2 ?_⟩
  · intro h
    exact ht.1 (e.injective (Subtype.ext (h.symm.trans h0.symm)))
  · intro h
    exact ht.2 (e.injective (Subtype.ext (h.trans h1.symm)))

/-- Attach one filled triangle or capped rectangle along each
maximal sector of the band disk. The construction keeps every
middle seam mark on the resulting rim. -/
theorem exists_chamberSourceDisk
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (hF : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val ∧
      ((F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1))
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hr : ∀ i, 0 < r i) (hpq : ∀ i, p i ≠ q i)
    (orders : ChamberOrders F hr) (capped : ChamberIndex p q r → Bool) :
    Nonempty (ChamberSourceDisk (fun i t u => (hF i t u).2) orders capped) := by
  classical
  obtain ⟨H, g, hm, hge, hgd, hgr, hgp⟩ := exists_all_chamber_arcs_on_band_rim F hF hd hr hpq orders
  choose e he using (fun j : ChamberSector orders =>
    exists_sector_interval_chart (orders j.1).marks j.2)
  choose E hE using (fun j : ChamberSector orders => exists_sectorSource_disk (capped j.1))
  let P : DiskAttachingFamily H E := {
    baseArc := fun j => g j ∘ e j
    patchArc := fun j => sectorOuter (capped j.1)
    base_continuous := fun j => (hge j).isEmbedding.continuous_iff.mp (e j).continuous
    patch_continuous := fun j => sectorOuter_continuous (capped j.1)
    base_injective := fun j => (hge j).isEmbedding.injective.comp (e j).injective
    patch_injective := fun j => sectorOuter_injective (capped j.1)
    base_rim := fun j t => hgr j (e j t)
    patch_rim := fun j t => (hE j _).mpr (sectorOuter_mem_frontier (capped j.1) t)
    base_disjoint := by
      intro j k hjk
      apply (hgd hjk).mono
      · rintro _ ⟨t, rfl⟩
        exact mem_range_self (e j t)
      · rintro _ ⟨t, rfl⟩
        exact mem_range_self (e k t)
  }
  letI : Fintype (ChamberSector orders) := Fintype.ofFinite _
  letI : CompactSpace (BandAttachment F) := H.symm.compactSpace
  letI compactSector (j : ChamberSector orders) : CompactSpace (SectorSource (capped j.1)) :=
    isCompact_iff_compactSpace.mp (isCompact_sectorSourceBody (capped j.1))
  obtain ⟨G, hbase, hpatch⟩ := exists_familyAttachment_disk P
  refine ⟨{
    bandChart := H
    sectorChart := E
    attach := P
    disk := G
    angleChart := e
    angleChart_val := he
    outer := fun _ _ => rfl
    projection := fun j t => hgp j (e j t)
    base_rim := hbase
    patch_rim := ?_
    middle_rim := ?_ }⟩
  · intro j x
    exact (hpatch j x).trans (and_congr (hE j x) Iff.rfl)
  · intro i b t
    apply (hbase _).mpr
    refine ⟨hm i b t, ?_⟩
    intro j
    rintro ⟨u, hu, hEq⟩
    have hopen := sector_interval_chart_open (orders j.1).marks j.2 (e j) (he j) hu
    exact band_middle_avoids_open_chamber_sector F hF hd hr hpq j.1.val j.1.property
      (orders j.1) j.2 (g j) (hgp j) i b t (e j u) hopen hEq.symm

end Bolza.CutMeshPlanarNormalChamberSourceAssembly
