/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalMaximalSectorLabels

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalSectorSourceCover

open Set Metric
open PaperSkeleton.BersDraft.CutMeshExistPeriodMarks
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalBandAttachmentFibres
open CutMeshPlanarNormalBandHalfPatches CutMeshPlanarNormalChamberAttachmentFibres
open CutMeshPlanarNormalChamberRunPasting CutMeshPlanarNormalChamberSectorOrder
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalMaximalSectorLabels CutMeshPlanarNormalPeriodGapPaths
open CutMeshPlanarNormalSectorEndIntervals CutMeshPlanarNormalSectorIntervals
open CutMeshPlanarNormalSphereCapInversion

variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}

/-- A lifted frontier contains both copies of each middle end on it. -/
theorem middle_copies_mem_sector_lifts
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (hF : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val ∧
      ((F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1))
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hr : ∀ i, 0 < r i) (hpq : ∀ i, p i ≠ q i)
    (s : ι → Bool) (hs : (strictChamber p q r s).Nonempty)
    (D : ChamberSectorOrder (closure (strictChamber p q r s)) (chamberMiddleEnds F hr s))
    (g : ∀ j, sectorInterval D.marks j → BandAttachment F) (hg : ∀ j, Continuous (g j))
    (hp : ∀ j (x : sectorInterval D.marks j),
      attachedBandMap F (fun a t u => (hF a t u).2) (g j x) =
        includeComplex (D.chart (circlePoint x.val)).val)
    (l : ι) (hf : (F l (extremeLevel (hr l) (s l), bandMiddle)).val ∈
      frontier (closure (strictChamber p q r s))) (b : Bool) :
    bandMiddleSource F l b (extremeLevel (hr l) (s l)) ∈ ⋃ j, range (g j) := by
  let z := (F l (extremeLevel (hr l) (s l), bandMiddle)).val
  let θ := D.chart.symm ⟨z, hf⟩
  have hθ : (D.chart θ).val = z :=
    congrArg (fun x : frontier (closure (strictChamber p q r s)) => x.val)
      (D.chart.apply_symm_apply ⟨z, hf⟩)
  have hm : θ ∈ (fun x => (D.chart x).val) ⁻¹' chamberMiddleEnds F hr s := by
    change (D.chart θ).val ∈ chamberMiddleEnds F hr s
    rw [hθ]
    exact ⟨l, rfl⟩
  rw [← D.marks.covers] at hm
  obtain ⟨j, hj⟩ := hm
  have hj' : circlePoint (D.marks.point j) = θ := hj
  have hmark : (D.chart (circlePoint (D.marks.point j))).val = z :=
    (congrArg (fun a => (D.chart a).val) hj').trans hθ
  let i := (finRotate (D.marks.length + 1)).symm j
  have hrot : finRotate (D.marks.length + 1) i = j := (finRotate _).apply_symm_apply j
  have he : (D.chart (circlePoint (sectorEnd D.marks i).val)).val = z := by
    change (D.chart (circlePoint (D.marks.cuts i.succ))).val = z
    rw [gap_target, hrot]
    exact hmark
  have hstart : (D.chart (circlePoint (sectorStart D.marks j).val)).val = z := by
    change (D.chart (circlePoint (D.marks.cuts j.castSucc))).val = z
    rw [PeriodMarks.cuts, Fin.snoc_castSucc]
    exact hmark
  obtain ⟨d, he', hs'⟩ :=
    maximal_sector_lifts_at_middle F hF hd hr hpq s hs D i j l he hstart
      (g i) (g j) (hg i) (hg j) (hp i) (hp j)
  by_cases hb : b = d
  · subst b
    exact mem_iUnion.mpr ⟨i, sectorEnd D.marks i, he'⟩
  · have hb' : b = !d := by cases b <;> cases d <;> simp_all
    rw [hb']
    exact mem_iUnion.mpr ⟨j, sectorStart D.marks j, hs'⟩

/-- The union of the source attaching arcs is the entire inverse image
of the chamber frontier under the band projection. -/
theorem sector_lifts_cover_frontier_preimage
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (hF : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val ∧
      ((F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1))
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hr : ∀ i, 0 < r i) (hpq : ∀ i, p i ≠ q i)
    (s : ι → Bool) (hs : (strictChamber p q r s).Nonempty)
    (D : ChamberSectorOrder (closure (strictChamber p q r s)) (chamberMiddleEnds F hr s))
    (g : ∀ j, sectorInterval D.marks j → BandAttachment F) (hg : ∀ j, Continuous (g j))
    (hp : ∀ j (x : sectorInterval D.marks j),
      attachedBandMap F (fun a t u => (hF a t u).2) (g j x) =
        includeComplex (D.chart (circlePoint x.val)).val) :
    (⋃ j, range (g j)) = attachedBandMap F (fun a t u => (hF a t u).2) ⁻¹'
      (includeComplex '' frontier (closure (strictChamber p q r s))) := by
  let π := attachedBandMap F (fun a t u => (hF a t u).2)
  ext a
  constructor
  · intro ha
    obtain ⟨j, x, rfl⟩ := mem_iUnion.mp ha
    exact ⟨_, (D.chart (circlePoint x.val)).property, (hp j x).symm⟩
  · rintro ⟨z, hz, hz'⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp (show z ∈ ⋃ j, range (chamberSectorPath D j) by
      rwa [chamber_sector_closed_cover D])
    rw [chamber_sector_closed_range D j] at hj
    obtain ⟨t, ht, rfl⟩ := hj
    let x : sectorInterval D.marks j := ⟨t, ht⟩
    have he : π (g j x) = π a := (hp j x).trans hz'
    rcases (attachedBand_chamber_frontier_fibre F hF hd hr hpq s hs hz (g j x) a (hp j x)).mp he
      with h | ⟨l, b, h₁, h₂⟩
    · exact mem_iUnion.mpr ⟨j, x, h⟩
    · have hz₁ : (F l (extremeLevel (hr l) (s l), bandMiddle)).val ∈
          frontier (closure (strictChamber p q r s)) := by
        have hproj := ((attachedBand_middle_image F (fun a t u => (hF a t u).2)
          l b (extremeLevel (hr l) (s l))).symm.trans ((congrArg π h₁).symm.trans (hp j x)))
        exact (OnePoint.coe_eq_coe.mp hproj).symm ▸ hz
      rw [h₂]
      exact middle_copies_mem_sector_lifts F hF hd hr hpq s hs D g hg hp l hz₁ (!b)

end Bolza.CutMeshPlanarNormalSectorSourceCover
