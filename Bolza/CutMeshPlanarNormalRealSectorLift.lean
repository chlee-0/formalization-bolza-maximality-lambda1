/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalChamberSectorOrder
public import Bolza.CutMeshPlanarNormalSectorRefinement
import Bolza.CutMeshPlanarNormalClosedPatchPasting

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalRealSectorLift

open Set Metric
open PaperSkeleton.BersDraft.CutMeshExistPeriodMarks
open PaperSkeleton.BersDraft.CutMeshExistPeriodGaps
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalBandAttachmentFibres
open CutMeshPlanarNormalBandHalfPatches CutMeshPlanarNormalChamberAttachmentFibres
open CutMeshPlanarNormalChamberSectorOrder CutMeshPlanarNormalChamberRunPasting
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalClosedPatchPasting
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalSectorIntervals CutMeshPlanarNormalSectorRefinement
open CutMeshPlanarNormalSphereCapInversion

variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ} {T : Set UnitAddCircle}

/-- Paste fine arc lifts on the real coordinate of one sector.
The two endpoints of a full turn are distinct domain points, with
the same projected middle mark. -/
theorem exists_real_chamber_sector_lift
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (hF : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val ∧
      ((F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1))
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hr : ∀ i, 0 < r i) (hpq : ∀ i, p i ≠ q i)
    (s : ι → Bool) (hs : (strictChamber p q r s).Nonempty)
    (D : ChamberSectorOrder (closure (strictChamber p q r s)) (chamberMiddleEnds F hr s))
    (N : PeriodMarks T)
    (hmarks : (fun z => (D.chart z).val) ⁻¹' chamberMiddleEnds F hr s ⊆ T)
    (hstart : N.start = D.marks.start) (i : Fin (D.marks.length + 1))
    (lift : ∀ j, sectorInterval N j → BandAttachment F)
    (hc : ∀ j, Continuous (lift j))
    (hpres : ∀ j (x : sectorInterval N j), attachedBandMap F (fun k t u => (hF k t u).2) (lift j x) =
      includeComplex (D.chart (circlePoint x.val)).val) :
    ∃ g : sectorInterval D.marks i → BandAttachment F, Continuous g ∧
      (∀ x, attachedBandMap F (fun k t u => (hF k t u).2) (g x) =
        includeComplex (D.chart (circlePoint x.val)).val) ∧
      ∀ j (hj : sectorInterval N j ⊆ sectorInterval D.marks i) (x : sectorInterval N j),
        g ⟨x.val, hj x.property⟩ = lift j x := by
  let J := {j // sectorInterval N j ⊆ sectorInterval D.marks i}
  let P (j : J) := sectorInterval N j.val
  let hR (k : ι) (t : LevelInterval (r k)) (u : unitInterval) := (hF k t u).2
  have hagree (j k : J) (x : ℝ) (hj : x ∈ P j) (hk : x ∈ P k) :
      lift j.val ⟨x, hj⟩ = lift k.val ⟨x, hk⟩ := by
    by_cases h : j = k
    · subst k
      rfl
    have hne : j.val ≠ k.val := fun he => h (Subtype.ext he)
    have hinner := overlap_inside_sector D.marks N i hne j.property k.property hj hk
    let z := D.chart (circlePoint x)
    have hz : z.val ∉ chamberMiddleEnds F hr s := by
      have hgap : circlePoint x ∈ ⋃ l, gap D.marks l := mem_iUnion.mpr ⟨i, x, hinner, rfl⟩
      rw [iUnion_gap] at hgap
      exact hgap
    have hx := hpres j.val ⟨x, hj⟩
    have hy := hpres k.val ⟨x, hk⟩
    rcases (attachedBand_chamber_frontier_fibre F hF hd hr hpq s hs z.property
      (lift j.val ⟨x, hj⟩) (lift k.val ⟨x, hk⟩) hx).mp (hx.trans hy.symm) with he | ⟨l, b, hl, _⟩
    · exact he
    have he := (attachedBand_middle_image F hR l b (extremeLevel (hr l) (s l))).symm.trans
      ((congrArg (attachedBandMap F hR) hl).symm.trans hx)
    exact (hz ⟨l, OnePoint.coe_eq_coe.mp he⟩).elim
  obtain ⟨g, hg, hgl⟩ := exists_closed_patch_paste P (fun _ => isClosed_Icc)
    (fun j => lift j.val) (fun j => hc j.val) hagree
  have hcover : (⋃ j, P j) = sectorInterval D.marks i :=
    refined_intervals_cover_sector D.marks N hmarks hstart i
  let toUnion (x : sectorInterval D.marks i) : ⋃ j, P j :=
    ⟨x.val, by rw [hcover]; exact x.property⟩
  have hcont : Continuous toUnion := continuous_subtypeVal.subtype_mk _
  have hres (j : J) (x : P j) : (g ∘ toUnion) ⟨x.val, j.property x.property⟩ = lift j.val x :=
    (congrArg g (Subtype.ext rfl : toUnion ⟨x.val, j.property x.property⟩ =
      ⟨x.val, mem_iUnion.mpr ⟨j, x.property⟩⟩)).trans (hgl j x)
  refine ⟨g ∘ toUnion, hg.comp hcont, ?_, fun j hj x => hres ⟨j, hj⟩ x⟩
  intro x
  obtain ⟨j, hj⟩ := mem_iUnion.mp (toUnion x).property
  have hx : (⟨x.val, j.property hj⟩ : sectorInterval D.marks i) = x := Subtype.ext rfl
  have he := (congrArg (g ∘ toUnion) hx).symm.trans (hres j ⟨x.val, hj⟩)
  exact (congrArg (attachedBandMap F hR) he).trans (hpres j.val ⟨x.val, hj⟩)

end Bolza.CutMeshPlanarNormalRealSectorLift
