/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalChamberSectorOrder
public import Bolza.CutMeshPlanarNormalBandSourceHausdorff
import all Bolza.CutMeshPlanarNormalPeriodGapPaths
import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalSectorLiftEmbedding

open Set Metric Topology
open PaperSkeleton.BersDraft.CutMeshExistPeriodMarks
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalBandAttachmentFibres
open CutMeshPlanarNormalBandSourceHausdorff CutMeshPlanarNormalBandHalfPatches
open CutMeshPlanarNormalChamberSectorOrder CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalSectorIntervals
open CutMeshPlanarNormalPeriodGapPaths CutMeshPlanarNormalSphereCapInversion

/-- A lifted sector is a closed attaching arc once the two lifts of
the period ends are distinct in the full-turn case. -/
theorem sector_lift_closedEmbedding {ι : Type} [Finite ι]
    {p q : ι → ℂ} {r : ι → ℝ}
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1)
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    {S middle : Set ℂ} (D : ChamberSectorOrder S middle) (i : Fin (D.marks.length + 1))
    (g : sectorInterval D.marks i → BandAttachment F) (hg : Continuous g)
    (hpres : ∀ x, attachedBandMap F hR (g x) = includeComplex (D.chart (circlePoint x.val)).val)
    (hend : ∀ x y, x.val = D.marks.start → y.val = D.marks.start + 1 → g x ≠ g y) :
    IsClosedEmbedding g := by
  letI bandHausdorff : T2Space (BandAttachment F) := bandAttachment_t2 F hR hd
  letI sectorCompact : CompactSpace (sectorInterval D.marks i) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact (sectorInterval D.marks i))
  apply hg.isClosedEmbedding
  intro x y h
  have hv : (D.chart (circlePoint x.val)).val = (D.chart (circlePoint y.val)).val :=
    OnePoint.coe_eq_coe.mp ((hpres x).symm.trans
      ((congrArg (attachedBandMap F hR) h).trans (hpres y)))
  have he := D.chart.injective (Subtype.ext hv)
  rcases (closed_turn_fibre D.marks.start (sector_interval_subset_turn D.marks i x.property)
    (sector_interval_subset_turn D.marks i y.property)).mp he with hv' | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact Subtype.ext hv'
  · exact (hend x y hx hy h).elim
  · exact (hend y x hy hx h.symm).elim

theorem proper_sector_lift_closedEmbedding {ι : Type} [Finite ι]
    {p q : ι → ℂ} {r : ι → ℝ}
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1)
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    {S middle : Set ℂ} (D : ChamberSectorOrder S middle) (hn : 0 < D.marks.length)
    (i : Fin (D.marks.length + 1))
    (g : sectorInterval D.marks i → BandAttachment F) (hg : Continuous g)
    (hpres : ∀ x, attachedBandMap F hR (g x) = includeComplex (D.chart (circlePoint x.val)).val) :
    IsClosedEmbedding g := by
  apply sector_lift_closedEmbedding F hR hd D i g hg hpres
  intro x y hx hy _
  have hlo : D.marks.cuts i.castSucc ≤ D.marks.start := x.property.1.trans_eq hx
  have hhi : D.marks.start + 1 ≤ D.marks.cuts i.succ := hy.symm.trans_le y.property.2
  have hstep : D.marks.cuts i.castSucc + 1 ≤ D.marks.start + 1 :=
    add_le_add hlo le_rfl
  exact (not_lt_of_ge (hstep.trans hhi)) (gap_short D.marks hn i)

/-- Opposite middle seam labels give the missing endpoint test for a
full-turn sector in a leaf chamber. -/
theorem sector_lift_closedEmbedding_of_opposite_ends {ι : Type} [Finite ι]
    {p q : ι → ℂ} {r : ι → ℝ}
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1)
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    {S middle : Set ℂ} (D : ChamberSectorOrder S middle) (i : Fin (D.marks.length + 1))
    (g : sectorInterval D.marks i → BandAttachment F) (hg : Continuous g)
    (hpres : ∀ x, attachedBandMap F hR (g x) = includeComplex (D.chart (circlePoint x.val)).val)
    (j : ι) (b : Bool) (l : LevelInterval (r j))
    (hfirst : g ⟨D.marks.cuts i.castSucc, le_rfl, (D.marks.cuts_strictMono Fin.castSucc_lt_succ).le⟩ =
      bandMiddleSource F j b l)
    (hlast : g ⟨D.marks.cuts i.succ, (D.marks.cuts_strictMono Fin.castSucc_lt_succ).le, le_rfl⟩ =
      bandMiddleSource F j (!b) l) :
    IsClosedEmbedding g := by
  apply sector_lift_closedEmbedding F hR hd D i g hg hpres
  intro x y hx hy h
  let a : sectorInterval D.marks i :=
    ⟨D.marks.cuts i.castSucc, le_rfl, (D.marks.cuts_strictMono Fin.castSucc_lt_succ).le⟩
  let c : sectorInterval D.marks i :=
    ⟨D.marks.cuts i.succ, (D.marks.cuts_strictMono Fin.castSucc_lt_succ).le, le_rfl⟩
  have hxa : x = a := Subtype.ext (le_antisymm
    (hx.trans_le (sector_interval_subset_turn D.marks i a.property).1) x.property.1)
  have hyc : y = c := Subtype.ext (le_antisymm y.property.2
    ((sector_interval_subset_turn D.marks i c.property).2.trans_eq hy.symm))
  have he := (congrArg g hxa).symm.trans (h.trans (congrArg g hyc))
  exact bandMiddleSource_ne_other F j b l ((hfirst.symm.trans he).trans hlast)

end Bolza.CutMeshPlanarNormalSectorLiftEmbedding
