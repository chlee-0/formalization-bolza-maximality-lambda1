/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusTailChamber
public import Bolza.CutMeshPlanarNormalAllChamberArcs
public import Bolza.CutMeshPlanarNormalSectorSourceCover
public import Bolza.CutMeshPlanarNormalBandMiddleRim

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusMiddleSectorEnds

open Set Metric
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalBandAttachment
open CutMeshPlanarNormalBandAttachmentFibres CutMeshPlanarNormalBandHalfPatches
open CutMeshPlanarNormalBandMiddleRim CutMeshPlanarNormalChamberRunPasting
open CutMeshPlanarNormalChamberSectorOrder CutMeshPlanarNormalChordLine
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalSectorIntervals CutMeshPlanarNormalSectorSourceCover
open CutMeshPlanarNormalSphereCapInversion G4AnnulusTailChamber
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval

variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}

variable (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
variable (hF : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val ∧
  ((F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1))
variable (hr : ∀ i, 0 < r i)

/-- The marked lift of a middle-side endpoint is an endpoint of an
actual sector attaching arc, on the labelled copy of that half-band. -/
theorem exists_sector_end_at_middle_copy
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hpq : ∀ i, p i ≠ q i)
    (orders : ∀ s : ChamberIndex p q r,
      ChamberSectorOrder (closure (strictChamber p q r s.val)) (chamberMiddleEnds F hr s.val))
    (g : ∀ (s : ChamberIndex p q r) (j : Fin ((orders s).marks.length + 1)),
      sectorInterval (orders s).marks j → BandAttachment F)
    (hg : ∀ s j, Continuous (g s j))
    (hproj : ∀ s j x, attachedBandMap F (fun i t u => (hF i t u).2) (g s j x) =
      includeComplex ((orders s).chart (circlePoint x.val)).val)
    (i : ι) (side bit : Bool) :
    ∃ (s : ChamberIndex p q r) (j : Fin ((orders s).marks.length + 1))
      (x : sectorInterval (orders s).marks j),
      s.val i = side ∧
      (x.val = (orders s).marks.cuts j.castSucc ∨ x.val = (orders s).marks.cuts j.succ) ∧
      g s j x = bandMiddleSource F i bit (extremeLevel (hr i) side) := by
  obtain ⟨s, hsi, hs, hfront⟩ := exists_chamber_at_middle_end F hF hd hr hpq i side
  let S : ChamberIndex p q r := ⟨s, hs⟩
  have hf : (F i (extremeLevel (hr i) (s i), bandMiddle)).val ∈
      frontier (closure (strictChamber p q r s)) := by rwa [hsi]
  have hmem := middle_copies_mem_sector_lifts F hF hd hr hpq s hs (orders S) (g S) (hg S)
    (hproj S) i hf bit
  obtain ⟨j, x, hx⟩ := mem_iUnion.mp hmem
  have hedge : x.val = (orders S).marks.cuts j.castSucc ∨
      x.val = (orders S).marks.cuts j.succ := by
    by_contra! hn
    have hopen : x.val ∈ Ioo ((orders S).marks.cuts j.castSucc) ((orders S).marks.cuts j.succ) :=
      ⟨lt_of_le_of_ne x.property.1 (Ne.symm hn.1), lt_of_le_of_ne x.property.2 hn.2⟩
    exact band_middle_avoids_open_chamber_sector F hF hd hr hpq s hs (orders S) j (g S j)
      (hproj S j) i bit (extremeLevel (hr i) (s i)) x hopen hx.symm
  refine ⟨S, j, x, hsi, hedge, ?_⟩
  rwa [hsi] at hx

end Bolza.G4AnnulusMiddleSectorEnds
