/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBandWindowMatch
import all Bolza.CutMeshPlanarNormalActualChamberRim

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalBandSlotTrace

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open PaperSkeleton.BersDraft.CutMeshEqualityPantsTreeMarks
open CutMeshPlanarNormalRim CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalMarkedCircle
open CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalForestWindows CutMeshPlanarNormalCircleChords
open CutMeshPlanarNormalActualChamberRim CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalChordLine

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

private theorem slot_trace_iff (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p q : RetainedSlot M removed) (hpq : p ≠ q) {w : ℝ}
    (a b : LevelInterval w → unitInterval) (σ : LevelInterval w ≃ₜ QuarterWindow)
    (g h : unitInterval ≃ₜ unitInterval) (h₀ : h 0 = 0) (h₁ : h 1 = 1)
    (ha : ∀ t, g (a t) = windowParameter (σ t)) (hb : ∀ t, h (b t) = windowParameter (σ t))
    (A : Set ℂ)
    (htrace : range (roundSlot R E hE p ∘ edgeInterval.symm ∘ a) ∪
      range (roundSlot R E hE q ∘ edgeInterval.symm ∘ b) = A ∩ sphere 0 1)
    (u : unitInterval) :
    roundSlot R E hE p (edgeInterval.symm u) ∈ A ↔ ∃ t, g u = windowParameter (σ t) := by
  constructor
  · intro hA
    have hu : roundSlot R E hE p (edgeInterval.symm u) ∈
        range (roundSlot R E hE p ∘ edgeInterval.symm ∘ a) ∪
          range (roundSlot R E hE q ∘ edgeInterval.symm ∘ b) := by
      rw [htrace]
      exact ⟨hA, roundSlot_mem_sphere R E hE p _⟩
    rcases hu with ⟨t, ht⟩ | ⟨t, ht⟩
    · have he := roundSlot_eq_cutSide R E hE p p (edgeInterval.symm (a t)) (edgeInterval.symm u) ht
      have hparam := edgeInterval.symm.injective ((cutSide_closedEmbedding R D p.val).injective he)
      exact ⟨t, (congrArg g hparam.symm).trans (ha t)⟩
    · have hop := window_preimage_open h h₀ h₁ (σ t) (hb t)
      have he := roundSlot_eq_cutSide R E hE q p (edgeInterval.symm (b t)) (edgeInterval.symm u) ht
      exact (hpq (Subtype.ext (cutSide_open_disjoint R q.property hop.1 hop.2 _ he).symm)).elim
  · rintro ⟨t, ht⟩
    have hu := g.injective (ht.trans (ha t).symm)
    rw [hu]
    have hm : roundSlot R E hE p (edgeInterval.symm (a t)) ∈
        range (roundSlot R E hE p ∘ edgeInterval.symm ∘ a) ∪
          range (roundSlot R E hE q ∘ edgeInterval.symm ∘ b) := Or.inl ⟨t, rfl⟩
    rw [htrace] at hm
    exact hm.1

/-- In the normalized parameter of either original slot, the band
occupies exactly the common closed window. The signed secant level
of each point in that window is the matched level. -/
theorem exists_slot_band_coordinates (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p q : RetainedSlot M removed) (hpq : p ≠ q) {r : ℝ} (B : BandWindowMatch R E hE p q r)
    (s : RetainedSlot M removed) (hs : s = p ∨ s = q) :
    let P := roundPoint (circleMidpoint R E hE p)
    let Q := roundPoint (circleMidpoint R E hE q)
    let f := fun u : unitInterval => roundSlot R E hE s (edgeInterval.symm u)
    ∃ g : unitInterval ≃ₜ unitInterval, g 0 = 0 ∧ g 1 = 1 ∧
      (∀ u, f u ∈ closedBand P Q B.width ↔ ∃ t, g u = windowParameter (B.levels t)) ∧
      ∀ u t, g u = windowParameter (B.levels t) → chordSide P Q (f u) = t.val := by
  rcases hs with hsp | hsq
  · subst s
    refine ⟨B.leftMap, B.left_zero, B.left_one,
      slot_trace_iff R D E hE p q hpq B.leftParam B.rightParam B.levels B.leftMap B.rightMap
        B.right_zero B.right_one B.left_match B.right_match _ B.trace_exact, fun u t h => ?_⟩
    have he := B.leftMap.injective (h.trans (B.left_match t).symm)
    simpa only [he] using B.left_level t
  · subst s
    refine ⟨B.rightMap, B.right_zero, B.right_one,
      slot_trace_iff R D E hE q p (Ne.symm hpq) B.rightParam B.leftParam B.levels B.rightMap B.leftMap
        B.left_zero B.left_one B.right_match B.left_match _ ?_, fun u t h => ?_⟩
    · rw [union_comm]
      exact B.trace_exact
    · have he := B.rightMap.injective (h.trans (B.right_match t).symm)
      simpa only [he] using B.right_level t

end Bolza.CutMeshPlanarNormalBandSlotTrace
