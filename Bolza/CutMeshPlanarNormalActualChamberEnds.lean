/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalChamberEnds
public import Bolza.CutMeshPlanarNormalBandWindowMatch
import Bolza.CutMeshPlanarNormalRoundPartition

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalActualChamberEnds

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalChamberEnds
open CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalMarkedCircle CutMeshPlanarNormalRim
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalCircleChords CutMeshPlanarNormalRoundPartition

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

/-- Each of the two ends of each actual matched band has one chamber
on its outside, with the entire end as their intersection. -/
theorem actual_bandEnds_chambers (R : CellRealization K M) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    {ι : Type*} [Finite ι] (p q : ι → RetainedSlot M removed) (r : ι → ℝ)
    (B : ∀ i, BandWindowMatch R E hE (p i) (q i) (r i))
    (hpq : ∀ i, p i ≠ q i) :
    let m := roundPoint ∘ circleMidpoint R E hE
    let P := m ∘ p
    let Q := m ∘ q
    let w := fun i => (B i).width
    (Pairwise fun i j => Disjoint (closedBand (P i) (Q i) (w i)) (closedBand (P j) (Q j) (w j))) →
    ∀ i s, ∃! c : ι → Bool, c i = s ∧ (strictChamber P Q w c).Nonempty ∧
      closure (strictChamber P Q w c) ∩ closedBand (P i) (Q i) (w i) = bandEnd (P i) (Q i) (w i) s := by
  let m := roundPoint ∘ circleMidpoint R E hE
  let P := m ∘ p
  let Q := m ∘ q
  let w (i : ι) := (B i).width
  change (Pairwise fun i j => Disjoint (closedBand (P i) (Q i) (w i))
    (closedBand (P j) (Q j) (w j))) → ∀ i s, ∃! c : ι → Bool, c i = s ∧
      (strictChamber P Q w c).Nonempty ∧
      closure (strictChamber P Q w c) ∩ closedBand (P i) (Q i) (w i) = bandEnd (P i) (Q i) (w i) s
  intro hd i s
  have hneq : P i ≠ Q i := fun h => hpq i
    (circle_midpoint_injective R E hE (roundPoint_injective h))
  have hr : 0 < w i := (B i).positive
  have hle : -(w i) ≤ w i := (neg_nonpos.mpr hr.le).trans hr.le
  have hex : ∃ z ∈ ball (0 : ℂ) 1, signedSide (P i) (Q i) s z = w i := by
    cases s
    · obtain ⟨z, hz, he⟩ := (B i).secant_open (-(w i)) ⟨le_rfl, hle⟩
      refine ⟨z, hz, ?_⟩
      have hlevel : chordSide (P i) (Q i) z = -(w i) := he
      change -chordSide (P i) (Q i) z = w i
      rw [hlevel, neg_neg]
    · exact (B i).secant_open (w i) ⟨hle, le_rfl⟩
  obtain ⟨z, hz, he⟩ := hex
  exact exists_unique_chamber_at_bandEnd P Q w (fun j => (B j).positive) hd i hneq s hz he

end Bolza.CutMeshPlanarNormalActualChamberEnds
