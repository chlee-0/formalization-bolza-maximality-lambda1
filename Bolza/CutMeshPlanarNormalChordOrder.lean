/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalCircleOrder
public import Bolza.CutMeshPlanarNormalRoundPartition

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalChordOrder

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalMarkedCircle CutMeshPlanarNormalRim
open CutMeshPlanarNormalCircleLift CutMeshPlanarNormalCircleOrder CutMeshPlanarNormalRoundPartition

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

/-- With either occurrence of a forest pair as the start of the turn,
every other paired edge lies wholly on one of the two complementary
angular arcs. Thus the midpoint chords have nonalternating endpoints. -/
theorem forest_pairs_noninterleaving (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (hχ : (v : ℤ) - (e : ℤ) + (f : ℤ) + (b : ℤ) = 2)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p q : RetainedSlot M removed) (hpq : p ≠ q) (he : slotLabel p = slotLabel q)
    (ha : slotLabel p ∈ forestEdges M removed) (a : ℝ) (hstart : circlePoint a = circleMidpoint R E hE p) :
    let m := circleMidpoint R E hE
    let t := circleLift a (m q)
    a < t ∧ t < a + 1 ∧
      ∀ (r s : RetainedSlot M removed), slotLabel r = slotLabel s → slotLabel r ≠ slotLabel p →
        (circleLift a (m r) < t ↔ circleLift a (m s) < t) := by
  let m := circleMidpoint R E hE
  let t := circleLift a (m q)
  have hinj := circle_midpoint_injective R E hE
  have hat : a < t := circleLift_gt (fun h => hpq (hinj (hstart.symm.trans h.symm)))
  have hta : t < a + 1 := (circleLift_mem a (m q)).2
  have ht : circlePoint t = m q := circlePoint_lift a (m q)
  refine ⟨hat, hta, ?_⟩
  obtain ⟨U, V, hU, hV, hcov, hdis, h₀, h₁, hpairs⟩ := round_bridge_partition R D hχ E hE p q hpq he ha
  have hh : ({circlePoint a, circlePoint t} : Set UnitAddCircle) = {m p, m q} := by
    rw [hstart, ht]
  have hoff (r : RetainedSlot M removed) (hr : slotLabel r ≠ slotLabel p) :
      m r ∈ ({circlePoint a, circlePoint t} : Set UnitAddCircle)ᶜ := by
    rw [hh]
    intro hm
    rcases mem_insert_iff.mp hm with H | H
    · exact hr (congrArg slotLabel (hinj H))
    · exact hr ((congrArg slotLabel (hinj (mem_singleton_iff.mp H))).trans he.symm)
  intro r s hrs hr
  have hs : slotLabel s ≠ slotLabel p := fun he => hr (hrs.trans he)
  exact (same_arc_iff_same_color hat hta hU hV
    (by simpa only [hh] using hcov) (by simpa only [hh] using hdis)
    (by simpa only [hh] using h₀) (by simpa only [hh] using h₁)
    (hoff r hr) (hoff s hs)).mpr (hpairs r s hrs hr)

/-- Choose one marked disk for all the actual forest pairs. -/
theorem exists_ordered_rim_of_upstream (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (hχ : (v : ℤ) - (e : ℤ) + (f : ℤ) + (b : ℤ) = 2) (hd : MarkedDisk R removed) :
    ∃ (E : TreeCut R removed ≃ₜ Disk)
      (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed),
      let m := circleMidpoint R E hE
      Function.Injective m ∧
      ∀ (p q : RetainedSlot M removed), p ≠ q → slotLabel p = slotLabel q →
        slotLabel p ∈ forestEdges M removed →
        ∃ a : ℝ, circlePoint a = m p ∧
          let t := circleLift a (m q)
          a < t ∧ t < a + 1 ∧
            ∀ (r s : RetainedSlot M removed), slotLabel r = slotLabel s → slotLabel r ≠ slotLabel p →
              (circleLift a (m r) < t ↔ circleLift a (m s) < t) := by
  obtain ⟨E, hE⟩ := hd
  refine ⟨E, hE, circle_midpoint_injective R E hE, ?_⟩
  intro p q hpq he ha
  obtain ⟨a, hstart⟩ := QuotientAddGroup.mk_surjective (circleMidpoint R E hE p)
  exact ⟨a, hstart, forest_pairs_noninterleaving R D hχ E hE p q hpq he ha a hstart⟩

end Bolza.CutMeshPlanarNormalChordOrder
