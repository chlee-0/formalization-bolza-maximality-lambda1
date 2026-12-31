/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBandChamberRim
public import Bolza.CutMeshPlanarNormalBandSourceHausdorff

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalBandMiddleRim

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshExistPeriodGaps
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalBandAttachmentFibres
open CutMeshPlanarNormalBandChamberRim CutMeshPlanarNormalBandHalfPatches
open CutMeshPlanarNormalBandSourceHausdorff CutMeshPlanarNormalBandSourceDisk
open CutMeshPlanarNormalChamberAttachmentFibres CutMeshPlanarNormalChamberRunPasting
open CutMeshPlanarNormalChamberSectorOrder
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalSectorIntervals
open CutMeshPlanarNormalSphereCapInversion

variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}

variable (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
variable (hF : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val ∧
  ((F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1))

/-- The parameterized middle side is an embedded marked arc before
its forest identification, and lies on the band disk rim. -/
theorem exists_marked_band_middle_rim
    (hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1)
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hr : ∀ i, 0 < r i) :
    ∃ H : BandAttachment F ≃ₜ PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment.Disk,
      (∀ i b, IsClosedEmbedding (bandMiddleSource F i b)) ∧
      ∀ i b t, (H (bandMiddleSource F i b t)).val ∈ sphere (0 : Plane) 1 := by
  obtain ⟨H, _, hbox⟩ := exists_bandSource_disk F hR hd hr
  refine ⟨H, ?_, fun i b t => (hbox i b t 1).mpr (Or.inr (Or.inr rfl))⟩
  letI : T2Space (BandAttachment F) := bandAttachment_t2 F hR hd
  intro i b
  have htag : Continuous (fun t : LevelInterval (r i) => (b, t, (1 : unitInterval))) :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have hsigma := continuous_sigmaMk
    (σ := fun j : ι => Bool × (LevelInterval (r j) × unitInterval)) (i := i)
  have hc : Continuous (bandMiddleSource F i b) :=
    continuous_quot_mk.comp (continuous_inr.comp (hsigma.comp htag))
  apply hc.isClosedEmbedding
  intro t u h
  have hn : (1 : unitInterval) ≠ 0 := fun he =>
    one_ne_zero (congrArg (fun v : unitInterval => v.val) he)
  have he := bandAttachment_off_outer_injective F
    (⟨i, b, t, 1⟩ : BandPatches r) ⟨i, b, u, 1⟩ hn hn h
  have hv : t.val = u.val :=
    congrArg (fun v : BandPatches r => v.2.2.1.val) he
  exact Subtype.ext hv

/-- A lifted chamber sector can touch a middle side only at a sector
endpoint. Thus gluing along the open attaching arcs preserves the middle marks. -/
theorem band_middle_avoids_open_chamber_sector
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hr : ∀ i, 0 < r i) (hpq : ∀ i, p i ≠ q i)
    (s : ι → Bool) (hs : (strictChamber p q r s).Nonempty)
    (D : ChamberSectorOrder (closure (strictChamber p q r s)) (chamberMiddleEnds F hr s))
    (j : Fin (D.marks.length + 1)) (g : sectorInterval D.marks j → BandAttachment F)
    (hg : ∀ x, attachedBandMap F (fun i t u => (hF i t u).2) (g x) =
      includeComplex (D.chart (circlePoint x.val)).val)
    (i : ι) (b : Bool) (t : LevelInterval (r i)) (x : sectorInterval D.marks j)
    (hx : x.val ∈ Ioo (D.marks.cuts j.castSucc) (D.marks.cuts j.succ)) :
    bandMiddleSource F i b t ≠ g x := by
  intro he
  let π := attachedBandMap F (fun i t u => (hF i t u).2)
  have hz : (F i (t, bandMiddle)).val = (D.chart (circlePoint x.val)).val :=
    OnePoint.coe_eq_coe.mp ((attachedBand_middle_image F (fun i t u => (hF i t u).2) i b t).symm.trans
      ((congrArg π he).trans (hg x)))
  have hz' : (F i (t, bandMiddle)).val ∈ frontier (closure (strictChamber p q r s)) :=
    hz.symm ▸ (D.chart (circlePoint x.val)).property
  have hgap : circlePoint x.val ∈ ⋃ l, gap D.marks l := mem_iUnion.mpr ⟨j, x.val, hx, rfl⟩
  rw [iUnion_gap] at hgap
  have hval := middle_level_of_chamber_frontier F hF hd hr hpq s hs i t hz'
  exact hgap ⟨i, (congrArg (fun v => (F i (v, bandMiddle)).val) hval.symm).trans hz⟩

end Bolza.CutMeshPlanarNormalBandMiddleRim
