/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalMaximalSectorLabels
public import Bolza.CutMeshPlanarNormalAngularSectorIncidence
public import Bolza.CutMeshPlanarNormalSectorLiftEmbedding
public import Bolza.CutMeshPlanarNormalFineChamberLifts

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalSectorAttachingArcs

open Set Metric Topology
open PaperSkeleton.BersDraft.CutMeshExistPeriodMarks
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalBandAttachmentFibres
open CutMeshPlanarNormalBandHalfPatches CutMeshPlanarNormalChamberRunPasting
open CutMeshPlanarNormalChamberSectorOrder CutMeshPlanarNormalChordLine
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalFineChamberLifts
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalMaximalSectorLabels
open CutMeshPlanarNormalPeriodGapPaths CutMeshPlanarNormalSectorEndIntervals
open CutMeshPlanarNormalAngularSectorIncidence CutMeshPlanarNormalSectorIntervals
open CutMeshPlanarNormalSectorLiftEmbedding CutMeshPlanarNormalSphereCapInversion

variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}

/-- Every maximal sector has a closed attaching arc in the band
attachment. The source arcs are pairwise disjoint, even when their
projections share a middle mark. -/
theorem exists_disjoint_chamber_attaching_arcs
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (hF : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val ∧
      ((F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1))
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hr : ∀ i, 0 < r i) (hpq : ∀ i, p i ≠ q i)
    (s : ι → Bool) (hs : (strictChamber p q r s).Nonempty)
    (D : ChamberSectorOrder (closure (strictChamber p q r s)) (chamberMiddleEnds F hr s)) :
    ∃ lift : ∀ i, sectorInterval D.marks i → BandAttachment F,
      (∀ i, IsClosedEmbedding (lift i)) ∧
      (Pairwise fun i j => Disjoint (range (lift i)) (range (lift j))) ∧
      ∀ i (x : sectorInterval D.marks i),
        attachedBandMap F (fun b t u => (hF b t u).2) (lift i x) =
          includeComplex (D.chart (circlePoint x.val)).val := by
  obtain ⟨g, hg, hp⟩ := exists_chamber_sector_lifts F hF hd hr hpq s hs D
  let π := attachedBandMap F (fun b t u => (hF b t u).2)
  have hpoint (i : Fin (D.marks.length + 1)) :
      (D.chart (circlePoint (sectorEnd D.marks i).val)).val ∈ chamberMiddleEnds F hr s := by
    change (D.chart (circlePoint (D.marks.cuts i.succ))).val ∈ _
    rw [gap_target]
    exact D.marks.point_mem _
  have hop (i j : Fin (D.marks.length + 1))
      (he : circlePoint (sectorEnd D.marks i).val = circlePoint (sectorStart D.marks j).val) :
      g i (sectorEnd D.marks i) ≠ g j (sectorStart D.marks j) := by
    obtain ⟨l, hl⟩ := hpoint i
    have hj : (D.chart (circlePoint (sectorStart D.marks j).val)).val =
        (F l (extremeLevel (hr l) (s l), bandMiddle)).val :=
      (congrArg (fun z => (D.chart z).val) he.symm).trans hl.symm
    obtain ⟨b, hb, hb'⟩ :=
      maximal_sector_lifts_at_middle F hF hd hr hpq s hs D i j l hl.symm hj
        (g i) (g j) (hg i) (hg j) (hp i) (hp j)
    intro h
    exact bandMiddleSource_ne_other F l b (extremeLevel (hr l) (s l))
      (hb.symm.trans (h.trans hb'))
  refine ⟨g, ?_, ?_, hp⟩
  · intro i
    apply sector_lift_closedEmbedding F (fun b t u => (hF b t u).2) hd D i (g i) (hg i) (hp i)
    intro x y hx hy h
    have hstart := sector_eq_start_of_turn_start D.marks i hx
    have hend := sector_eq_end_of_turn_end D.marks i hy
    have he : circlePoint (sectorEnd D.marks i).val = circlePoint (sectorStart D.marks i).val :=
      (congrArg (fun z : sectorInterval D.marks i => circlePoint z.val) hend.symm).trans
        ((congrArg circlePoint hy).trans ((circlePoint_period D.marks.start).trans
          ((congrArg circlePoint hx).symm.trans
            (congrArg (fun z : sectorInterval D.marks i => circlePoint z.val) hstart))))
    have hEq : g i (sectorEnd D.marks i) = g i (sectorStart D.marks i) :=
      (congrArg (g i) hend.symm).trans (h.symm.trans (congrArg (g i) hstart))
    exact hop i i he hEq
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro z ⟨x, rfl⟩ ⟨y, h⟩
    have he : circlePoint x.val = circlePoint y.val :=
      D.chart.injective (Subtype.ext (OnePoint.coe_eq_coe.mp ((hp i x).symm.trans
        ((congrArg π h.symm).trans (hp j y)))))
    rcases distinct_sectors_contact D.marks hij he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hop i j he h.symm
    · exact hop j i he.symm h

end Bolza.CutMeshPlanarNormalSectorAttachingArcs
