/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBandChamberRim
import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalAllChamberArcs

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalBandChamberRim
open CutMeshPlanarNormalBandAttachmentFibres
open CutMeshPlanarNormalChamberRunPasting CutMeshPlanarNormalChamberSectorOrder
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalSectorIntervals
open CutMeshPlanarNormalSphereCapInversion

variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}

abbrev ChamberIndex (p q : ι → ℂ) (r : ι → ℝ) :=
  {s : ι → Bool // (strictChamber p q r s).Nonempty}

variable (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
variable (hF : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val ∧
  ((F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1))

/-- Distinct chambers have disjoint inverse images on the band source. -/
theorem disjoint_band_chamber_preimages (hr : ∀ i, 0 < r i) :
    Pairwise fun s t : ι → Bool =>
      Disjoint
        (attachedBandMap F (fun i u v => (hF i u v).2) ⁻¹'
          (includeComplex '' closure (strictChamber p q r s)))
        (attachedBandMap F (fun i u v => (hF i u v).2) ⁻¹'
          (includeComplex '' closure (strictChamber p q r t))) := by
  intro s t hst
  apply Set.disjoint_left.mpr
  rintro x ⟨a, ha, hax⟩ ⟨b, hb, hbx⟩
  have he : a = b := OnePoint.coe_eq_coe.mp (hax.trans hbx.symm)
  exact Set.disjoint_left.mp (strictChamber_closure_disjoint p q r hr hst) ha (he.symm ▸ hb)

/-- Select all sector lifts on one disk. Their ranges are disjoint
across the entire chamber family, so the finite attachment theorem
can use them as its base arcs. -/
theorem exists_all_chamber_arcs_on_band_rim
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hr : ∀ i, 0 < r i) (hpq : ∀ i, p i ≠ q i)
    (D : ∀ s : ChamberIndex p q r,
      ChamberSectorOrder (closure (strictChamber p q r s.val)) (chamberMiddleEnds F hr s.val)) :
    ∃ (H : BandAttachment F ≃ₜ PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment.Disk)
      (g : ∀ j : Σ s : ChamberIndex p q r, Fin ((D s).marks.length + 1),
        sectorInterval (D j.1).marks j.2 → BandAttachment F),
      (∀ i b t, (H (bandMiddleSource F i b t)).val ∈ sphere (0 : Plane) 1) ∧
      (∀ j, IsClosedEmbedding (g j)) ∧
      (Pairwise fun i j => Disjoint (range (g i)) (range (g j))) ∧
      (∀ j x, (H (g j x)).val ∈ sphere (0 : Plane) 1) ∧
      ∀ j x, attachedBandMap F (fun b t u => (hF b t u).2) (g j x) =
        includeComplex ((D j.1).chart (circlePoint x.val)).val := by
  obtain ⟨H, hm, hH⟩ := exists_chamber_arcs_on_band_rim F hF hd hr hpq
  have h (s : ChamberIndex p q r) := hH s.val s.property (D s)
  choose g hg hdg hrim hp using h
  refine ⟨H, fun j => g j.1 j.2, hm, fun j => hg j.1 j.2, ?_,
    fun j => hrim j.1 j.2, fun j => hp j.1 j.2⟩
  rintro ⟨s, i⟩ ⟨t, j⟩ hne
  by_cases hst : s = t
  · subst t
    exact hdg s (fun h : i = j => by subst j; exact hne rfl)
  · apply (disjoint_band_chamber_preimages F hF hr (fun e => hst (Subtype.ext e))).mono
    · rintro _ ⟨x, rfl⟩
      have hz := frontier_subset_closure ((D s).chart (circlePoint x.val)).property
      rw [closure_closure] at hz
      exact ⟨_, hz, (hp s i x).symm⟩
    · rintro _ ⟨x, rfl⟩
      have hz := frontier_subset_closure ((D t).chart (circlePoint x.val)).property
      rw [closure_closure] at hz
      exact ⟨_, hz, (hp t j x).symm⟩

end Bolza.CutMeshPlanarNormalAllChamberArcs
