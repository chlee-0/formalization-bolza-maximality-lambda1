/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBandSourceDisk
public import Bolza.CutMeshPlanarNormalChamberFrontier
public import Bolza.CutMeshPlanarNormalSectorAttachingArcs
import all Bolza.CutMeshPlanarNormalSphereDisks
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalBandChamberRim

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (leftPoint rightPoint)
open PaperSkeleton.BersDraft.HyperellipticQuotientSphereTwoCells (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalBandAttachmentReindex
open CutMeshPlanarNormalBandAttachmentFibres CutMeshPlanarNormalBandDepth
open CutMeshPlanarNormalBandPatchMap CutMeshPlanarNormalBandSourceDisk
open CutMeshPlanarNormalChamberFrontier CutMeshPlanarNormalChamberRunPasting
open CutMeshPlanarNormalChamberSectorOrder CutMeshPlanarNormalChordLine
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalSectorAttachingArcs CutMeshPlanarNormalSectorIntervals
open CutMeshPlanarNormalSphereCapInversion CutMeshPlanarNormalSphereDisks

variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}

variable (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
variable (hF : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val ∧
  ((F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1))

/-- A band point belongs to a closed chamber only on its transverse end. -/
theorem band_level_of_chamber_contact
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (s : ι → Bool) (hs : (strictChamber p q r s).Nonempty)
    (i : ι) (t : LevelInterval (r i)) (u : unitInterval)
    (hz : (F i (t, u)).val ∈ closure (strictChamber p q r s)) :
    t.val = -r i ∨ t.val = r i := by
  rw [closure_strictChamber_eq_weak p q r s hs] at hz
  have h := hz.2 i
  cases hsi : s i with
  | false =>
    have h₁ : r i ≤ -t.val := by simpa [signedSide, hsi, hlevel i t u] using h
    have h₂ : t.val ≤ -r i := by linarith only [h₁]
    exact Or.inl (le_antisymm h₂ t.property.1)
  | true =>
    have h₁ : r i ≤ t.val := by simpa [signedSide, hsi, hlevel i t u] using h
    exact Or.inr (le_antisymm t.property.2 h₁)

/-- The full inverse image of a closed chamber along the band projection
lies on the rim of the band source disk. -/
theorem band_chamber_preimage_on_rim
    (H : BandAttachment F ≃ₜ PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment.Disk)
    (hbase : ∀ x, (H (leftPoint _ _ x)).val ∈ sphere (0 : Plane) 1 ↔
      x.val ∈ sphere (0 : ℂ) 1 ∧ ∀ i b, x ∉ outerBandPoint F i b '' bandLevelInterior (r i))
    (hbox : ∀ i (b : Bool) (t : LevelInterval (r i)) (u : unitInterval),
      (H (rightPoint _ _ ⟨i, b, t, u⟩)).val ∈ sphere (0 : Plane) 1 ↔
        t.val = -r i ∨ t.val = r i ∨ u = 1)
    (s : ι → Bool) (hs : (strictChamber p q r s).Nonempty)
    (x : BandAttachment F) {z : ℂ} (hz : z ∈ closure (strictChamber p q r s))
    (hx : attachedBandMap F (fun i t u => (hF i t u).2) x = includeComplex z) :
    (H x).val ∈ sphere (0 : Plane) 1 := by
  obtain ⟨v, rfl⟩ := Quot.exists_rep x
  cases v with
  | inl w =>
    have hsub : strictChamber p q r s ⊆ closedBall (0 : ℂ) 1 := fun _ h => h.1
    have hzB : z ∈ closedBall (0 : ℂ) 1 :=
      closure_minimal hsub isClosed_closedBall hz
    let zD : Disk := ⟨z, hzB⟩
    have hx' : roundSphereFront zD = roundSphereBack w := hx.symm
    obtain ⟨a, ha, hw⟩ := (roundSphere_cross zD w).mp hx'
    have hz' : w.val = z := congrArg (fun u : Disk => u.val) (hw.trans ha.symm)
    have hwR : w.val ∈ sphere (0 : ℂ) 1 := by
      rw [hw]
      exact a.property
    apply (hbase w).mpr
    refine ⟨hwR, ?_⟩
    rintro i b ⟨t, ht, he⟩
    have he' : (F i (t, bandDepth b 0)).val = z :=
      (congrArg (fun u : Disk => u.val) he).trans hz'
    rcases band_level_of_chamber_contact F (fun j v w => (hF j v w).1)
      s hs i t (bandDepth b 0) (he'.symm ▸ hz) with h | h
    · exact ht.1 h
    · exact ht.2 h
  | inr w =>
    obtain ⟨i, b, t, u⟩ := w
    have hx' : includeComplex (F i (t, bandDepth b u)).val = includeComplex z := hx
    have hz' : (F i (t, bandDepth b u)).val ∈ closure (strictChamber p q r s) :=
      (OnePoint.coe_eq_coe.mp hx').symm ▸ hz
    apply (hbox i b t u).mpr
    rcases band_level_of_chamber_contact F (fun j v w => (hF j v w).1)
      s hs i t (bandDepth b u) hz' with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- The maximal lifts are pairwise disjoint closed arcs on the actual
band disk rim, with their original angular projection. -/
theorem exists_chamber_arcs_on_band_rim
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hr : ∀ i, 0 < r i) (hpq : ∀ i, p i ≠ q i) :
    ∃ H : BandAttachment F ≃ₜ PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment.Disk,
      (∀ i b t, (H (bandMiddleSource F i b t)).val ∈ sphere (0 : Plane) 1) ∧
      ∀ (s : ι → Bool) (_ : (strictChamber p q r s).Nonempty)
        (D : ChamberSectorOrder (closure (strictChamber p q r s)) (chamberMiddleEnds F hr s)),
        ∃ g : ∀ i, sectorInterval D.marks i → BandAttachment F,
          (∀ i, IsClosedEmbedding (g i)) ∧
          (Pairwise fun i j => Disjoint (range (g i)) (range (g j))) ∧
          (∀ i x, (H (g i x)).val ∈ sphere (0 : Plane) 1) ∧
          ∀ i (x : sectorInterval D.marks i),
            attachedBandMap F (fun b t u => (hF b t u).2) (g i x) =
              includeComplex (D.chart (circlePoint x.val)).val := by
  obtain ⟨H, hbase, hbox⟩ := exists_bandSource_disk F (fun i t u => (hF i t u).2) hd hr
  refine ⟨H, fun i b t => (hbox i b t 1).mpr (Or.inr (Or.inr rfl)), fun s hs D => ?_⟩
  obtain ⟨g, hg, hdg, hp⟩ := exists_disjoint_chamber_attaching_arcs F hF hd hr hpq s hs D
  refine ⟨g, hg, hdg, ?_, hp⟩
  intro i x
  have hz := frontier_subset_closure (D.chart (circlePoint x.val)).property
  rw [closure_closure] at hz
  exact band_chamber_preimage_on_rim F hF H hbase hbox s hs (g i x) hz (hp i x)

end Bolza.CutMeshPlanarNormalBandChamberRim
