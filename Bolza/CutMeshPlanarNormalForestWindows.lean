/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalForestChords
public import Bolza.CutMeshPlanarNormalChordNeighborhoods

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalForestWindows

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment
open PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedTransport
open PaperSkeleton.BersDraft.CutMeshEqualityPantsRoundRim
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open CutMeshPlanarNormalBridgeParameters CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalMarkedCircle CutMeshPlanarNormalRim
open CutMeshPlanarNormalCircleChords CutMeshPlanarNormalForestChords
open CutMeshPlanarNormalChordNeighborhoods

local notation "edgeMidpoint" => CutMeshPlanarNormalBridgeParameters.midpoint

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

/-- The entire side occurrence in the round chart, with its original edge parameter. -/
def roundSlot (R : CellRealization K M) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p : RetainedSlot M removed) (u : EdgeDomain) : ℂ :=
  roundPoint (toCircle R E hE (cutSide R removed p.val u) ⟨p.val, p.property, u, rfl⟩)

theorem roundSlot_continuous (R : CellRealization K M) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p : RetainedSlot M removed) : Continuous (roundSlot R E hE p) := by
  have hc : Continuous (fun u : EdgeDomain => (E (cutSide R removed p.val u)).val) :=
    continuous_subtypeVal.comp (E.continuous.comp (cutSide_continuous R removed p.val))
  let f (u : EdgeDomain) : Rim :=
    ⟨(E (cutSide R removed p.val u)).val, (hE _).mpr ⟨p.val, p.property, u, rfl⟩⟩
  have hf : Continuous f := hc.subtype_mk _
  exact roundPoint_continuous.comp (rimCircle.continuous.comp hf)

theorem roundSlot_mem_sphere (R : CellRealization K M) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p : RetainedSlot M removed) (u : EdgeDomain) : roundSlot R E hE p u ∈ sphere (0 : ℂ) 1 :=
  mem_sphere_zero_iff_norm.mpr (roundPoint_norm _)

/-- Trim the actual paired side occurrences by one common interval, small
enough to place both windows in the disjoint neighborhood of their chord. -/
theorem exists_forest_chord_windows_closed (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (hχ : (v : ℤ) - (e : ℤ) + (f : ℤ) + (b : ℤ) = 2)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p q : {a : Fin e // a ∈ forestEdges M removed} → RetainedSlot M removed)
    (hpair : ∀ i, p i ≠ q i ∧ slotLabel (p i) = i.val ∧ slotLabel (q i) = i.val) :
    let m := roundSlot R E hE
    let chord := fun i => segment ℝ (m (p i) edgeMidpoint) (m (q i) edgeMidpoint)
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ δ < 1 / 2 ∧
      Pairwise (fun i j => Disjoint (cthickening ε (chord i)) (cthickening ε (chord j))) ∧
      let I := {u : EdgeDomain | |(edgeInterval u).val - 1 / 2| ≤ δ}
      ∀ i, m (p i) '' I ∪ m (q i) '' I ⊆ thickening ε (chord i) := by
  let m := roundSlot R E hE
  obtain ⟨ε, hε, hdis⟩ := exists_disjoint_closed_chord_neighborhoods
    (fun i => m (p i) edgeMidpoint) (fun i => m (q i) edgeMidpoint) (disjoint_forest_chords R D hχ E hE p q hpair)
  let t₀ := edgeInterval edgeMidpoint
  have ht₀ : edgeInterval.symm t₀ = edgeMidpoint := edgeInterval.symm_apply_apply _
  obtain ⟨δ, hδ, hsmall, hw⟩ := exists_common_chord_windows
    (fun i t => m (p i) (edgeInterval.symm t)) (fun i t => m (q i) (edgeInterval.symm t)) t₀
    (fun i => ((roundSlot_continuous R E hE (p i)).comp edgeInterval.symm.continuous).continuousAt)
    (fun i => ((roundSlot_continuous R E hE (q i)).comp edgeInterval.symm.continuous).continuousAt) ε hε
  refine ⟨ε, δ, hε, hδ, hsmall, hdis, ?_⟩
  let I := {u : EdgeDomain | |(edgeInterval u).val - 1 / 2| ≤ δ}
  have hin (u : EdgeDomain) (hu : u ∈ I) : edgeInterval u ∈ closedBall t₀ δ := by
    change dist (edgeInterval u).val t₀.val ≤ δ
    rw [Real.dist_eq, show t₀.val = 1 / 2 from midpoint_coordinate]
    exact hu
  have hwin (i : {a : Fin e // a ∈ forestEdges M removed}) :
      (fun t => m (p i) (edgeInterval.symm t)) '' closedBall t₀ δ ∪
          (fun t => m (q i) (edgeInterval.symm t)) '' closedBall t₀ δ ⊆
        thickening ε (segment ℝ (m (p i) edgeMidpoint) (m (q i) edgeMidpoint)) := by
    simpa only [ht₀] using hw i
  change ∀ i : {a : Fin e // a ∈ forestEdges M removed},
    m (p i) '' I ∪ m (q i) '' I ⊆ thickening ε (segment ℝ (m (p i) edgeMidpoint) (m (q i) edgeMidpoint))
  intro i x hx
  rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · exact hwin i (Or.inl ⟨edgeInterval u, hin u hu, congrArg (m (p i)) (edgeInterval.symm_apply_apply u)⟩)
  · exact hwin i (Or.inr ⟨edgeInterval u, hin u hu, congrArg (m (q i)) (edgeInterval.symm_apply_apply u)⟩)

/-- Trim the actual paired side occurrences by one common interval, small
enough to place both windows in the disjoint neighborhood of their chord. -/
theorem exists_forest_chord_windows (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (hχ : (v : ℤ) - (e : ℤ) + (f : ℤ) + (b : ℤ) = 2)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p q : {a : Fin e // a ∈ forestEdges M removed} → RetainedSlot M removed)
    (hpair : ∀ i, p i ≠ q i ∧ slotLabel (p i) = i.val ∧ slotLabel (q i) = i.val) :
    let m := roundSlot R E hE
    let chord := fun i => segment ℝ (m (p i) edgeMidpoint) (m (q i) edgeMidpoint)
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ δ < 1 / 2 ∧
      Pairwise (fun i j => Disjoint (thickening ε (chord i)) (thickening ε (chord j))) ∧
      let I := {u : EdgeDomain | |(edgeInterval u).val - 1 / 2| ≤ δ}
      ∀ i, m (p i) '' I ∪ m (q i) '' I ⊆ thickening ε (chord i) := by
  obtain ⟨ε, δ, hε, hδ, hsmall, hd, hw⟩ := exists_forest_chord_windows_closed R D hχ E hE p q hpair
  refine ⟨ε, δ, hε, hδ, hsmall, ?_, hw⟩
  intro i j hij
  exact (hd hij).mono (thickening_subset_cthickening ε _) (thickening_subset_cthickening ε _)

end Bolza.CutMeshPlanarNormalForestWindows
