/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalChamberFineOrder
public import Bolza.CutMeshPlanarNormalSectorEndIntervals

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalMaximalSectorLabels

open Set Metric
open PaperSkeleton.BersDraft.CutMeshExistPeriodMarks
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalActualFrontierSubdivision CutMeshPlanarNormalBandAttachment
open CutMeshPlanarNormalBandAttachmentFibres CutMeshPlanarNormalBandHalfPatches
open CutMeshPlanarNormalChamberFineOrder CutMeshPlanarNormalChamberRunPasting
open CutMeshPlanarNormalChamberSeamReadout CutMeshPlanarNormalChamberSectorOrder
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalPeriodGapPaths CutMeshPlanarNormalSectorEndIntervals
open CutMeshPlanarNormalSectorIntervals CutMeshPlanarNormalSphereCapInversion

private theorem restrict_lift_to_fine_arc {Y : Type} [TopologicalSpace Y] {Z : Type}
    (π : Y → Z) (includePoint : ℂ → Z) {S T U : Set ℂ}
    (D : ChamberSectorOrder S T) (N : ChamberSectorOrder S U) (hchart : N.chart = D.chart)
    (i : Fin (D.marks.length + 1)) (j : Fin (N.marks.length + 1))
    (hj : sectorInterval N.marks j ⊆ sectorInterval D.marks i)
    (g : sectorInterval D.marks i → Y) (hg : Continuous g)
    (hpres : ∀ x, π (g x) = includePoint (D.chart (circlePoint x.val)).val) :
    ∃ f : unitInterval → Y, Continuous f ∧
      (∀ t, π (f t) = includePoint (chamberSectorPath N j t)) ∧
      (∀ h : (sectorStart N.marks j).val = (sectorStart D.marks i).val,
        f 0 = g (sectorStart D.marks i)) ∧
      (∀ h : (sectorEnd N.marks j).val = (sectorEnd D.marks i).val,
        f 1 = g (sectorEnd D.marks i)) := by
  obtain ⟨E, hE⟩ := exists_sector_interval_chart N.marks j
  let intoSector (x : sectorInterval N.marks j) : sectorInterval D.marks i :=
    ⟨x.val, hj x.property⟩
  have hc : Continuous intoSector := continuous_subtypeVal.subtype_mk _
  refine ⟨g ∘ intoSector ∘ E, hg.comp (hc.comp E.continuous), ?_, ?_, ?_⟩
  · intro t
    change π (g (intoSector (E t))) =
      includePoint (N.chart (circlePoint (Path.segment _ _ t))).val
    rw [hpres]
    change includePoint (D.chart (circlePoint (E t).val)).val = _
    exact congrArg₂ (fun H : UnitAddCircle ≃ₜ ↥(frontier S) => fun a : ℝ =>
      includePoint (H (circlePoint a)).val) hchart.symm (hE t)
  · intro h
    apply congrArg g
    apply Subtype.ext
    change (E 0).val = _
    exact (hE 0).trans ((Path.source _).trans h)
  · intro h
    apply congrArg g
    apply Subtype.ext
    change (E 1).val = _
    exact (hE 1).trans ((Path.target _).trans h)

variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}

/-- At a middle mark, the ending and starting maximal lifts have opposite
source labels. This includes the two ends of a single full-turn lift. -/
theorem maximal_sector_lifts_at_middle
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (hF : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val ∧
      ((F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1))
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hr : ∀ i, 0 < r i) (hpq : ∀ i, p i ≠ q i)
    (s : ι → Bool) (hs : (strictChamber p q r s).Nonempty)
    (D : ChamberSectorOrder (closure (strictChamber p q r s)) (chamberMiddleEnds F hr s))
    (i j : Fin (D.marks.length + 1)) (l : ι)
    (hi : (D.chart (circlePoint (sectorEnd D.marks i).val)).val =
      (F l (extremeLevel (hr l) (s l), bandMiddle)).val)
    (hj : (D.chart (circlePoint (sectorStart D.marks j).val)).val =
      (F l (extremeLevel (hr l) (s l), bandMiddle)).val)
    (g : sectorInterval D.marks i → BandAttachment F)
    (k : sectorInterval D.marks j → BandAttachment F)
    (hg : Continuous g) (hk : Continuous k)
    (hg' : ∀ x, attachedBandMap F (fun b t u => (hF b t u).2) (g x) =
      includeComplex (D.chart (circlePoint x.val)).val)
    (hk' : ∀ x, attachedBandMap F (fun b t u => (hF b t u).2) (k x) =
      includeComplex (D.chart (circlePoint x.val)).val) :
    ∃ b, g (sectorEnd D.marks i) = bandMiddleSource F l b (extremeLevel (hr l) (s l)) ∧
      k (sectorStart D.marks j) = bandMiddleSource F l (!b) (extremeLevel (hr l) (s l)) := by
  let M := range (fun z : ι × Bool × Fin 3 =>
    (F z.1 (extremeLevel (hr z.1) z.2.1, transverseMarks z.2.2)).val)
  obtain ⟨U, N, hn, hchart, hstart, hmid, hm⟩ :=
    exists_anchored_frontier_subdivision D (marks := M) (finite_range _) (finite_range _)
  have hsub : (fun x => (D.chart x).val) ⁻¹' chamberMiddleEnds F hr s ⊆
      (fun x => (N.chart x).val) ⁻¹' U := by
    intro θ hθ
    change (N.chart θ).val ∈ U
    exact hmid ((congrArg (fun H : UnitAddCircle ≃ₜ ↥(frontier (closure (strictChamber p q r s))) =>
      (H θ).val) hchart.symm) ▸ hθ)
  obtain ⟨a, ha, ha₁⟩ := (refined_sector_endpoint_intervals D.marks N.marks hsub hstart i).2
  obtain ⟨c, hc, hc₀⟩ := (refined_sector_endpoint_intervals D.marks N.marks hsub hstart j).1
  let π := attachedBandMap F (fun b t u => (hF b t u).2)
  obtain ⟨u, hu, hu', _, hu₁⟩ :=
    restrict_lift_to_fine_arc π includeComplex D N hchart i a ha g hg hg'
  obtain ⟨v, hv, hv', hv₀, _⟩ :=
    restrict_lift_to_fine_arc π includeComplex D N hchart j c hc k hk hk'
  let A := orderedFrontierSubdivision N hn
  have hta : A.mark (finRotate (A.length + 1) a) =
      (F l (extremeLevel (hr l) (s l), bandMiddle)).val := by
    change (N.chart (circlePoint (N.marks.point (finRotate (N.marks.length + 1) a)))).val = _
    rw [← gap_target, ← show (sectorEnd N.marks a).val = N.marks.cuts a.succ from rfl, ha₁]
    exact (congrArg (fun H : UnitAddCircle ≃ₜ ↥(frontier (closure (strictChamber p q r s))) =>
      (H (circlePoint (sectorEnd D.marks i).val)).val) hchart).trans hi
  have hsc : A.mark c = (F l (extremeLevel (hr l) (s l), bandMiddle)).val := by
    change (N.chart (circlePoint (N.marks.point c))).val = _
    have hcut : (sectorStart N.marks c).val = N.marks.point c := by
      change N.marks.cuts c.castSucc = N.marks.point c
      rw [PeriodMarks.cuts, Fin.snoc_castSucc]
    rw [← hcut, hc₀]
    exact (congrArg (fun H : UnitAddCircle ≃ₜ ↥(frontier (closure (strictChamber p q r s))) =>
      (H (circlePoint (sectorStart D.marks j).val)).val) hchart).trans hj
  have hac : a ≠ c := by
    intro h
    subst c
    apply (show (1 : unitInterval) ≠ 0 from one_ne_zero)
    apply A.arc_injective a
    rw [Path.target, Path.source, hta, hsc]
  obtain ⟨b, hbu, hbv⟩ :=
    marked_subdivision_lifts_at_middle F hF hd hr hpq s hs A hm hac l hta hsc u v hu hv hu' hv'
  exact ⟨b, (hu₁ ha₁).symm.trans hbu, (hv₀ hc₀).symm.trans hbv⟩

end Bolza.CutMeshPlanarNormalMaximalSectorLabels
