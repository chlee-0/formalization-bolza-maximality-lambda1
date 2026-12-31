/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalChamberSourceAssembly
public import Bolza.CutMeshPlanarNormalNormalizedSectorSource
public import Bolza.CutMeshPlanarNormalFamilyDiskIncidence
import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalNormalizedChamberDisk

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalBandAttachmentFibres
open CutMeshPlanarNormalChamberSourceDisk CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalFiniteDiskAssembly CutMeshPlanarNormalFiniteDiskCharts
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalNormalizedSectorSource

variable {ι : Type} {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}

/-- The sector attachment with the flat inner angular intervals
collapsed in its cuff sources. Its base arc parameters are those
of the uncompressed chamber attachment. -/
structure NormalizedChamberDisk (A : ChamberSourceDisk hR orders capped)
    (g : ChamberSector orders → unitInterval → unitInterval) (hm : ∀ j, Monotone (g j)) where
  sectorChart : ∀ j : ChamberSector orders, NormalizedSectorSource (capped j.1) (g j) ≃ₜ Disk
  attach : DiskAttachingFamily A.bandChart sectorChart
  disk : FamilyAttachment attach ≃ₜ Disk
  baseArc_eq : ∀ j t, attach.baseArc j t = A.attach.baseArc j t
  patchArc_eq : ∀ j t, attach.patchArc j t = normalizedSectorOuter (g j) (hm j) (capped j.1) t
  patch_rim : ∀ j (x : NormalizedSectorSource (capped j.1) (g j)),
    (disk (familyPatchPoint attach j x)).val ∈ sphere (0 : Plane) 1 ↔
      x.val ∈ frontier (normalizedSectorBody (g j) (capped j.1)) ∧
        x ∉ normalizedSectorOuter (g j) (hm j) (capped j.1) '' openParameters
  middle_rim : ∀ i b t,
    (disk (familyBasePoint attach (bandMiddleSource F i b t))).val ∈ sphere (0 : Plane) 1

variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}

abbrev NormalizedChamberDisk.Source (N : NormalizedChamberDisk A g hm) := FamilyAttachment N.attach

/-- After compressing the cuff angles, glue along the same disjoint
outer arcs. No marked middle seam is removed from the rim. -/
theorem exists_normalizedChamberDisk [Finite ι] (A : ChamberSourceDisk hR orders capped)
    (g : ChamberSector orders → unitInterval → unitInterval) (hg : ∀ j, Continuous (g j))
    (hm : ∀ j, Monotone (g j)) : Nonempty (NormalizedChamberDisk A g hm) := by
  classical
  choose E hE using (fun j : ChamberSector orders => exists_normalizedSector_disk (g j) (hm j) (capped j.1))
  let P : DiskAttachingFamily A.bandChart E := {
    baseArc := A.attach.baseArc
    patchArc := fun j => normalizedSectorOuter (g j) (hm j) (capped j.1)
    base_continuous := A.attach.base_continuous
    patch_continuous := fun j => normalizedSectorOuter_continuous (g j) (hg j) (hm j) (capped j.1)
    base_injective := A.attach.base_injective
    patch_injective := fun j => normalizedSectorOuter_injective (g j) (hm j) (capped j.1)
    base_rim := A.attach.base_rim
    patch_rim := fun j t => (hE j _).mpr (normalizedSectorOuter_mem_frontier (g j) (hm j) (capped j.1) t)
    base_disjoint := A.attach.base_disjoint
  }
  letI : Fintype (ChamberSector orders) := Fintype.ofFinite _
  letI : CompactSpace (CutMeshPlanarNormalBandAttachment.BandAttachment F) := A.bandChart.symm.compactSpace
  letI sectorCompact (j : ChamberSector orders) : CompactSpace (NormalizedSectorSource (capped j.1) (g j)) :=
    (E j).symm.compactSpace
  obtain ⟨H, hbase, hpatch⟩ := exists_familyAttachment_disk P
  refine ⟨⟨E, P, H, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩⟩
  · intro j x
    exact (hpatch j x).trans (and_congr (hE j x) Iff.rfl)
  · intro i b t
    exact (hbase _).mpr ((A.base_rim _).mp (A.middle_rim i b t))

/-- Read an original cuff-slot parameter on the normalized inner rim
of its sector. Strict increase on that slot gives a closed embedding
in the common disk. -/
theorem NormalizedChamberDisk.cuffSlot_arc [Finite ι] (N : NormalizedChamberDisk A g hm)
    (j : ChamberSector orders) (hj : capped j.1 = true)
    (hg : Continuous (g j)) (u : unitInterval → unitInterval)
    (hu : Continuous u) (hi : Function.Injective (g j ∘ u)) :
    let a := fun t => familyPatchPoint N.attach j
      (normalizedSectorParameter (g j) (hm j) (capped j.1) 0 (u t))
    IsClosedEmbedding a ∧ ∀ t, (N.disk (a t)).val ∈ sphere (0 : Plane) 1 := by
  classical
  let a₀ (t : unitInterval) : NormalizedSectorSource (capped j.1) (g j) :=
    normalizedSectorParameter (g j) (hm j) (capped j.1) 0 (u t)
  let a := familyPatchPoint N.attach j ∘ a₀
  change IsClosedEmbedding a ∧ ∀ t, (N.disk (a t)).val ∈ sphere (0 : Plane) 1
  letI : Fintype (ChamberSector orders) := Fintype.ofFinite _
  letI sectorCompact (k : ChamberSector orders) :
      CompactSpace (NormalizedSectorSource (capped k.1) (g k)) := (N.sectorChart k).symm.compactSpace
  letI : T2Space N.Source := N.disk.isEmbedding.t2Space
  have hp : Continuous (familyPatchPoint N.attach j) := continuous_quot_mk.comp
    (continuous_inr.comp (continuous_sigmaMk
      (σ := fun k : ChamberSector orders => NormalizedSectorSource (capped k.1) (g k)) (i := j)))
  have ha : Continuous a := hp.comp
    ((normalizedSectorParameter_continuous (g j) hg (hm j) (capped j.1)).comp
      (continuous_const.prodMk hu))
  have hpi := (CutMeshPlanarNormalFamilyDiskIncidence.familyAttachment_incidence N.attach).2.1 j
  refine ⟨ha.isClosedEmbedding ?_, ?_⟩
  · intro s t he
    exact hi ((normalizedInner_fibre_of_capped (g j) (hm j) hj (u s) (u t)).mp (hpi he))
  · intro t
    apply (N.patch_rim j (a₀ t)).mpr
    refine ⟨normalizedInner_mem_frontier (g j) (hm j) hj (u t), ?_⟩
    rintro ⟨s, _, he⟩
    have hv := congrArg (fun z : NormalizedSectorSource (capped j.1) (g j) => z.val.1) he
    change (normalizedSectorOuter (g j) (hm j) (capped j.1) s).val.1 =
      (normalizedSectorParameter (g j) (hm j) (capped j.1) 0 (u t)).val.1 at hv
    rw [normalizedSectorOuter_val, normalizedSectorParameter_radius] at hv
    exact one_ne_zero hv

end Bolza.CutMeshPlanarNormalNormalizedChamberDisk
