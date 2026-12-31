/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalChamberMiddleMarks
public import Bolza.CutMeshPlanarNormalSectorIntervals
import Bolza.CutMeshPlanarNormalChamberRadiusChart
import Bolza.CutMeshPlanarNormalCircleLift

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalChamberSectorOrder

open Set Metric
open PaperSkeleton.BersDraft.CutMeshExistPeriodMarks
open PaperSkeleton.BersDraft.CutMeshExistPeriodGaps
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalCircleLift CutMeshPlanarNormalPeriodGapPaths
open CutMeshPlanarNormalSectorIntervals CutMeshPlanarNormalChamberRadiusChart
open CutMeshPlanarNormalChamberRunPasting CutMeshPlanarNormalChamberMiddleMarks
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalChordLine

/-- One marked turn of the frontier with cuts at precisely the middle
seam ends that belong to this chamber. -/
structure ChamberSectorOrder (S middle : Set ℂ) where
  chart : UnitAddCircle ≃ₜ ↥(frontier S)
  marks : PeriodMarks ((fun x => (chart x).val) ⁻¹' middle)

variable {S middle : Set ℂ}

theorem exists_chamber_sector_order (hK : IsCompact S) (hV : Convex ℝ S)
    (hI : (interior S).Nonempty) (hfin : middle.Finite)
    (hne : (middle ∩ frontier S).Nonempty) :
    Nonempty (ChamberSectorOrder S middle) := by
  obtain ⟨A⟩ := exists_chamber_frontier_homeomorph hK hV hI
  let f (x : UnitAddCircle) := (A x).val
  have hf : Function.Injective f := fun _ _ h => A.injective (Subtype.ext h)
  have hpre : (f ⁻¹' middle).Nonempty := by
    obtain ⟨z, hz, hfront⟩ := hne
    refine ⟨A.symm ⟨z, hfront⟩, ?_⟩
    change (A (A.symm ⟨z, hfront⟩)).val ∈ middle
    rwa [A.apply_symm_apply]
  obtain ⟨M⟩ := exists_periodMarks (hfin.preimage hf.injOn) hpre
  exact ⟨⟨A, M⟩⟩

/-- Traverse the full sector frontier from one marked middle seam to
the next, with one complete turn in the single-mark case. -/
def chamberSectorPath (D : ChamberSectorOrder S middle) (i : Fin (D.marks.length + 1)) :
    Path (D.chart (circlePoint (D.marks.point i))).val
      (D.chart (circlePoint (D.marks.point (finRotate (D.marks.length + 1) i)))).val :=
  (gapPath D.marks i).map (continuous_subtypeVal.comp D.chart.continuous)

theorem chamber_sector_endpoints (D : ChamberSectorOrder S middle)
    (i : Fin (D.marks.length + 1)) :
    chamberSectorPath D i 0 ∈ middle ∧ chamberSectorPath D i 1 ∈ middle := by
  rw [Path.source, Path.target]
  exact ⟨D.marks.point_mem i, D.marks.point_mem _⟩

theorem chamber_sector_open_range (D : ChamberSectorOrder S middle)
    (i : Fin (D.marks.length + 1)) :
    chamberSectorPath D i '' Ioo (0 : unitInterval) 1 =
      (fun x => (D.chart x).val) '' gap D.marks i := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨gapPath D.marks i t, ?_, rfl⟩
    rw [← gapPath_open_image D.marks i]
    exact ⟨t, ht, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rw [← gapPath_open_image D.marks i] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    exact ⟨t, ht, rfl⟩

theorem chamber_sector_open_cover (D : ChamberSectorOrder S middle) :
    (⋃ i, chamberSectorPath D i '' Ioo (0 : unitInterval) 1) = frontier S \ middle := by
  simp_rw [chamber_sector_open_range]
  rw [← image_iUnion, iUnion_gap]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(D.chart x).property, hx⟩
  · rintro ⟨hz, hn⟩
    let x := D.chart.symm ⟨z, hz⟩
    have hx : (D.chart x).val = z := congrArg Subtype.val (D.chart.apply_symm_apply ⟨z, hz⟩)
    refine ⟨x, ?_, hx⟩
    change (D.chart x).val ∉ middle
    rwa [hx]

theorem chamber_sector_closed_range (D : ChamberSectorOrder S middle)
    (i : Fin (D.marks.length + 1)) :
    range (chamberSectorPath D i) =
      (fun x : ℝ => (D.chart (circlePoint x)).val) '' sectorInterval D.marks i := by
  change range ((fun x => (D.chart x).val) ∘ gapPath D.marks i) = _
  rw [range_comp, sector_path_range, image_image] <;> rfl

theorem chamber_sector_closed_cover (D : ChamberSectorOrder S middle) :
    (⋃ i, range (chamberSectorPath D i)) = frontier S := by
  simp_rw [chamber_sector_closed_range]
  rw [← image_iUnion, sector_intervals_cover_turn]
  ext z
  constructor
  · rintro ⟨x, _, rfl⟩
    exact (D.chart (circlePoint x)).property
  · intro hz
    let x := D.chart.symm ⟨z, hz⟩
    refine ⟨circleLift D.marks.start x, ⟨(circleLift_mem _ _).1, (circleLift_mem _ _).2.le⟩, ?_⟩
    change (D.chart (circlePoint (circleLift D.marks.start x))).val = z
    rw [circlePoint_lift]
    exact congrArg Subtype.val (D.chart.apply_symm_apply ⟨z, hz⟩)

theorem exists_banded_chamber_sector_order {ι : Type} [Finite ι]
    {p q : ι → ℂ} {r : ι → ℝ}
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (hF : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hr : ∀ i, 0 < r i) (hpq : ∀ i, p i ≠ q i)
    (s : ι → Bool) (hs : (strictChamber p q r s).Nonempty)
    (i₀ : ι) (hi₀ : p i₀ ∈ sphere (0 : ℂ) 1) :
    Nonempty (ChamberSectorOrder (closure (strictChamber p q r s)) (chamberMiddleEnds F hr s)) := by
  obtain ⟨hK, hV⟩ := strictChamber_closure_compact_convex p q r s
  exact exists_chamber_sector_order hK hV (strictChamber_closure_interior_nonempty p q r s hs)
    (finite_range _) (chamber_middle_marks_nonempty F hF hd hr hpq s hs i₀ hi₀)

end Bolza.CutMeshPlanarNormalChamberSectorOrder
