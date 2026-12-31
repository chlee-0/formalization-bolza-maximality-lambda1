/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalAlignedBandSlots
public import Bolza.CutMeshPlanarNormalPairedWindow

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalBandWindowMatch

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open CutMeshPlanarNormalRim CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalMarkedCircle
open CutMeshPlanarNormalForestWindows CutMeshPlanarNormalCircleChords CutMeshPlanarNormalChordLine
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalAlignedBandSlots
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalPairedWindow

local notation "edgeMidpoint" => CutMeshPlanarNormalBridgeParameters.midpoint

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

/-- A narrowed band and the matching parameters on its two full slots. -/
structure BandWindowMatch (R : CellRealization K M) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p q : RetainedSlot M removed) (r : ℝ) where
  width : ℝ
  positive : 0 < width
  le_width : width ≤ r
  leftParam : LevelInterval width → unitInterval
  rightParam : LevelInterval width → unitInterval
  levels : LevelInterval width ≃ₜ QuarterWindow
  levels_zero : (levels (levelZero positive)).val = 1 / 2
  left_midpoint : leftParam (levelZero positive) = edgeInterval edgeMidpoint
  right_midpoint : rightParam (levelZero positive) = edgeInterval edgeMidpoint
  leftMap : unitInterval ≃ₜ unitInterval
  rightMap : unitInterval ≃ₜ unitInterval
  left_zero : leftMap 0 = 0
  left_one : leftMap 1 = 1
  right_zero : rightMap 0 = 0
  right_one : rightMap 1 = 1
  left_match : ∀ t, leftMap (leftParam t) = windowParameter (levels t)
  right_match : ∀ t, rightMap (rightParam t) = windowParameter (levels t)
  trace_exact :
    range (roundSlot R E hE p ∘ edgeInterval.symm ∘ leftParam) ∪
      range (roundSlot R E hE q ∘ edgeInterval.symm ∘ rightParam) =
        closedBand (roundPoint (circleMidpoint R E hE p)) (roundPoint (circleMidpoint R E hE q))
          width ∩ sphere 0 1
  left_level : ∀ t, chordSide (roundPoint (circleMidpoint R E hE p)) (roundPoint (circleMidpoint R E hE q))
    (roundSlot R E hE p (edgeInterval.symm (leftParam t))) = t.val
  right_level : ∀ t, chordSide (roundPoint (circleMidpoint R E hE p)) (roundPoint (circleMidpoint R E hE q))
    (roundSlot R E hE q (edgeInterval.symm (rightParam t))) = t.val
  secant_open : ∀ t ∈ Icc (-width) width, ∃ z ∈ ball (0 : ℂ) 1,
    chordSide (roundPoint (circleMidpoint R E hE p)) (roundPoint (circleMidpoint R E hE q)) z = t

theorem exists_band_window_match (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (hχ : (v : ℤ) - (e : ℤ) + (f : ℤ) + (b : ℤ) = 2)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p q : RetainedSlot M removed) (hpq : p ≠ q) (he : slotLabel p = slotLabel q)
    (ha : slotLabel p ∈ forestEdges M removed) {r : ℝ} (hr : 0 < r)
    (hs : ∀ t ∈ Icc (-r) r, ∃ z ∈ ball (0 : ℂ) 1,
      chordSide (roundPoint (circleMidpoint R E hE p)) (roundPoint (circleMidpoint R E hE q)) z = t) :
    Nonempty (BandWindowMatch R E hE p q r) := by
  obtain ⟨δ, hδ, hδr, u, w, hu, hw, hor, hu₀, hw₀, hint, htrace, hlevels⟩ :=
    exists_aligned_band_slot_parameters R D hχ E hE p q hpq he ha hr hs
  obtain ⟨σ, hσ, g, h, hg₀, hg₁, hh₀, hh₁, hmatch⟩ :=
    exists_paired_window_extension hδ u w hu hw hor hint
  exact ⟨⟨δ, hδ, hδr, u, w, σ, hσ, hu₀, hw₀, g, h, hg₀, hg₁, hh₀, hh₁,
    fun t => Subtype.ext (hmatch t).1, fun t => Subtype.ext (hmatch t).2,
    htrace, fun t => (hlevels t).1, fun t => (hlevels t).2,
    fun t ht => hs t ⟨(neg_le_neg hδr).trans ht.1, ht.2.trans hδr⟩⟩⟩

end Bolza.CutMeshPlanarNormalBandWindowMatch
