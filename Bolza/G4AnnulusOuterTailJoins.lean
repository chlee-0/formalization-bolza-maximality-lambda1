/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusMiddleSectorEnds
public import Bolza.CutMeshPlanarNormalChamberSourceDisk
public import Bolza.G4AnnulusWindowExtremeLevels
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusOuterTailJoins

open Set Metric
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalBandAttachment
open CutMeshPlanarNormalBandAttachmentFibres CutMeshPlanarNormalBandHalfPatches
open CutMeshPlanarNormalChamberRunPasting CutMeshPlanarNormalChamberSectorOrder
open CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalFiniteDiskAssembly CutMeshPlanarNormalFiniteDiskCharts
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalSectorIntervals
open CutMeshPlanarNormalSphereCapInversion G4AnnulusMiddleSectorEnds G4AnnulusWindowExtremeLevels

variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}
variable (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
variable (hF : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val ∧
  ((F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1))
variable (hr : ∀ i, 0 < r i)
variable {D : BandAttachment F ≃ₜ Disk}
variable {orders : ChamberOrders F hr}
variable {X : ChamberSector orders → Type} [∀ j, TopologicalSpace (X j)] {C : ∀ j, X j ≃ₜ Disk}

/-- With the selected affine sector charts, a labelled middle-band
endpoint attaches to a radial side at exactly its outer parameter. -/
theorem exists_outer_tail_join
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hpq : ∀ i, p i ≠ q i)
    (A : DiskAttachingFamily D C)
    (e : ∀ j : ChamberSector orders, unitInterval ≃ₜ sectorInterval (orders j.1).marks j.2)
    (he : ∀ j t, (e j t).val = Path.segment
      ((orders j.1).marks.cuts j.2.castSucc) ((orders j.1).marks.cuts j.2.succ) t)
    (hproj : ∀ j t, attachedBandMap F (fun k v u => (hF k v u).2) (A.baseArc j t) =
      includeComplex ((orders j.1).chart (circlePoint (e j t).val)).val)
    (i : ι) (side bit : Bool) :
    ∃ (j : ChamberSector orders) (u : unitInterval), j.1.val i = side ∧ (u = 0 ∨ u = 1) ∧
      familyPatchPoint A j (A.patchArc j u) =
        familyBasePoint A (bandMiddleSource F i bit (extremeLevel (hr i) side)) := by
  let g (s : ChamberIndex p q r) (j : Fin ((orders s).marks.length + 1)) :
      sectorInterval (orders s).marks j → BandAttachment F :=
    A.baseArc ⟨s, j⟩ ∘ (e ⟨s, j⟩).symm
  have hg (s : ChamberIndex p q r) (j : Fin ((orders s).marks.length + 1)) : Continuous (g s j) :=
    (A.base_continuous ⟨s, j⟩).comp (e ⟨s, j⟩).symm.continuous
  have hread (s : ChamberIndex p q r) (j : Fin ((orders s).marks.length + 1))
      (x : sectorInterval (orders s).marks j) :
      attachedBandMap F (fun k v u => (hF k v u).2) (g s j x) =
        includeComplex ((orders s).chart (circlePoint x.val)).val := by
    have h := hproj ⟨s, j⟩ ((e ⟨s, j⟩).symm x)
    rwa [(e ⟨s, j⟩).apply_symm_apply] at h
  obtain ⟨s, j, x, hside, hends, hx⟩ :=
    exists_sector_end_at_middle_copy F hF hr hd hpq orders g hg hread i side bit
  let k : ChamberSector orders := ⟨s, j⟩
  let u := (e k).symm x
  have h₀ := (he k 0).trans (Path.source _)
  have h₁ := (he k 1).trans (Path.target _)
  have hu : u = 0 ∨ u = 1 := by
    rcases hends with h | h
    · have hh : x = e k 0 := Subtype.ext (h.trans h₀.symm)
      left
      change (e k).symm x = 0
      rw [hh, (e k).symm_apply_apply]
    · have hh : x = e k 1 := Subtype.ext (h.trans h₁.symm)
      right
      change (e k).symm x = 1
      rw [hh, (e k).symm_apply_apply]
  have hglue : familyBasePoint A (A.baseArc k u) = familyPatchPoint A k (A.patchArc k u) :=
    Quot.sound ⟨(k, u), rfl, rfl⟩
  exact ⟨k, u, hside, hu, hglue.symm.trans (congrArg (familyBasePoint A) hx)⟩

/-- Read both tail joins at the two endpoints of the same forest
window, even when the window homeomorphism reverses the band levels. -/
theorem exists_both_window_tail_joins
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hpq : ∀ i, p i ≠ q i)
    (A : DiskAttachingFamily D C)
    (e : ∀ j : ChamberSector orders, unitInterval ≃ₜ sectorInterval (orders j.1).marks j.2)
    (he : ∀ j t, (e j t).val = Path.segment
      ((orders j.1).marks.cuts j.2.castSucc) ((orders j.1).marks.cuts j.2.succ) t)
    (hproj : ∀ j t, attachedBandMap F (fun k v u => (hF k v u).2) (A.baseArc j t) =
      includeComplex ((orders j.1).chart (circlePoint (e j t).val)).val)
    (i : ι) (bit : Bool) (L : LevelInterval (r i) ≃ₜ QuarterWindow) :
    let l : QuarterWindow := ⟨1 / 4, le_rfl, by norm_num⟩
    let h : QuarterWindow := ⟨3 / 4, by norm_num, le_rfl⟩
    ∃ (j k : ChamberSector orders) (u v : unitInterval),
      (u = 0 ∨ u = 1) ∧ (v = 0 ∨ v = 1) ∧
      familyPatchPoint A j (A.patchArc j u) = familyBasePoint A (bandMiddleSource F i bit (L.symm l)) ∧
      familyPatchPoint A k (A.patchArc k v) = familyBasePoint A (bandMiddleSource F i bit (L.symm h)) := by
  obtain ⟨side, hl, hh⟩ := window_endpoints_are_extreme_levels (hr i) L
  obtain ⟨j, u, _, hu, hj⟩ := exists_outer_tail_join F hF hr hd hpq A e he hproj i side bit
  obtain ⟨k, v, _, hv, hk⟩ := exists_outer_tail_join F hF hr hd hpq A e he hproj i (!side) bit
  let mid (t : LevelInterval (r i)) := familyBasePoint A (bandMiddleSource F i bit t)
  exact ⟨j, k, u, v, hu, hv, hj.trans (congrArg mid hl.symm), hk.trans (congrArg mid hh.symm)⟩

end Bolza.G4AnnulusOuterTailJoins
