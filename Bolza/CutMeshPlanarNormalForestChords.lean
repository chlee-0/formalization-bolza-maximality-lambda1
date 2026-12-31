/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalChordOrder
public import Bolza.CutMeshPlanarNormalCircleChords

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalForestChords

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalMarkedCircle CutMeshPlanarNormalRim
open CutMeshPlanarNormalCircleLift CutMeshPlanarNormalChordOrder
open CutMeshPlanarNormalRoundPartition CutMeshPlanarNormalCircleChords

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

/-- All actual bridge chords are disjoint for any supplied marked disk.
The selected slot occurrences are the two sides of each retained forest label. -/
theorem disjoint_forest_chords (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (hχ : (v : ℤ) - (e : ℤ) + (f : ℤ) + (b : ℤ) = 2)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p q : {a : Fin e // a ∈ forestEdges M removed} → RetainedSlot M removed)
    (hpair : ∀ i, p i ≠ q i ∧ slotLabel (p i) = i.val ∧ slotLabel (q i) = i.val) :
    let m := roundPoint ∘ circleMidpoint R E hE
    Pairwise fun i j => Disjoint (segment ℝ (m (p i)) (m (q i))) (segment ℝ (m (p j)) (m (q j))) := by
  let m := circleMidpoint R E hE
  change ∀ ⦃i j : {a : Fin e // a ∈ forestEdges M removed}⦄, i ≠ j →
    Disjoint (segment ℝ (roundPoint (m (p i))) (roundPoint (m (q i))))
      (segment ℝ (roundPoint (m (p j))) (roundPoint (m (q j))))
  intro i j hij
  obtain ⟨hi, hip, hiq⟩ := hpair i
  obtain ⟨_, hjp, hjq⟩ := hpair j
  have hinj := circle_midpoint_injective R E hE
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (m (p i))
  change circlePoint a = m (p i) at ha
  let t := circleLift a (m (q i))
  have ht : circlePoint t = m (q i) := circlePoint_lift a _
  have hlabels : slotLabel (p i) = slotLabel (q i) := hip.trans hiq.symm
  have hforest : slotLabel (p i) ∈ forestEdges M removed := by
    rw [hip]
    exact i.property
  obtain ⟨hat, hta, hord⟩ := forest_pairs_noninterleaving R D hχ E hE (p i) (q i) hi hlabels hforest a ha
  have hji : j.val ≠ i.val := fun he => hij (Subtype.ext he.symm)
  have hoff (r : RetainedSlot M removed) (hr : slotLabel r = j.val) :
      m r ∈ ({circlePoint a, circlePoint t} : Set UnitAddCircle)ᶜ := by
    rw [ha, ht]
    intro h
    rcases mem_insert_iff.mp h with he | he
    · exact hji (hr.symm.trans ((congrArg slotLabel (hinj he)).trans hip))
    · exact hji (hr.symm.trans ((congrArg slotLabel (hinj (mem_singleton_iff.mp he))).trans hiq))
  have hd : Disjoint (segment ℝ (roundPoint (circlePoint a)) (roundPoint (circlePoint t)))
      (segment ℝ (roundPoint (m (p j))) (roundPoint (m (q j)))) :=
    disjoint_chords_of_same_arc hat hta (hoff (p j) hjp) (hoff (q j) hjq)
      (hord (p j) (q j) (hjp.trans hjq.symm) (fun he => hji (hjp.symm.trans (he.trans hip))))
  rw [ha, ht] at hd
  exact hd

end Bolza.CutMeshPlanarNormalForestChords
