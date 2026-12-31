/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalActualSectorOrder
public import Bolza.CutMeshPlanarNormalChamberSourceAssembly
public import Bolza.CutMeshPlanarNormalCircleChords
import Bolza.CutMeshPlanarNormalRoundPartition

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalActualChamberSourceDisk

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open CutMeshPlanarNormalActualSectorOrder CutMeshPlanarNormalAllChamberArcs
open CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalChamberSourceAssembly CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalCircleChords
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalForestWindows CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalMarkedCircle CutMeshPlanarNormalRim CutMeshPlanarNormalRoundPartition
open CutMeshPlanarNormalWholeCuffChambers

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

/-- Use the actual marked band rectangles and the cuff chamber labels
to build the shared sector source disk. The original window and slot
coordinates are retained as inputs to the marked rim comparison. -/
theorem exists_actual_chamberSource_disk (R : CellRealization K M)
    (D : DualTree M Finset.univ removed) (hχ : (v : ℤ) - (e : ℤ) + (f : ℤ) + (b : ℤ) = 2)
    (hb : 1 < b) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ z : TreeCut R removed, (E z).val ∈ sphere (0 : Plane) 1 ↔ z ∈ retainedRim R removed)
    (p q : {a : Fin e // a ∈ forestEdges M removed} → RetainedSlot M removed)
    (hpq : ∀ i, p i ≠ q i ∧ slotLabel (p i) = i.val ∧ slotLabel (q i) = i.val)
    (r : {a : Fin e // a ∈ forestEdges M removed} → ℝ)
    (B : ∀ i, BandWindowMatch R E hE (p i) (q i) (r i)) :
    let J := {a : Fin e // a ∈ forestEdges M removed}
    let m := roundPoint ∘ circleMidpoint R E hE
    let P := m ∘ p
    let Q := m ∘ q
    let w := fun i => (B i).width
    (Pairwise fun i j => Disjoint (closedBand (P i) (Q i) (w i)) (closedBand (P j) (Q j) (w j))) →
    ∀ (F : ∀ i : J, (LevelInterval (w i) × unitInterval) ≃ₜ ↥(closedBand (P i) (Q i) (w i))),
      ∀ (hF : ∀ i t u, chordSide (P i) (Q i) (F i (t, u)).val = t.val ∧
        ((F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1)),
      ∃ (label : Fin b ↪ ChamberIndex P Q w)
        (orders : ChamberOrders F (fun i => (B i).positive))
        (capped : ChamberIndex P Q w → Bool),
        (∀ i, roundCuff R E hE i ⊆ frontier (closure (strictChamber P Q w (label i).val))) ∧
        (∀ s, capped s = true ↔ s ∈ range label) ∧
        Nonempty (ChamberSourceDisk (fun i t u => (hF i t u).2) orders capped) := by
  classical
  intro J m P Q w hd F hF
  obtain ⟨L, hL⟩ := whole_cuffs_in_distinct_chambers R D hχ E hE p q hpq r B
  have hlive (i : Fin b) : (strictChamber P Q w (L i)).Nonempty := by
    obtain ⟨z, hz⟩ := (hL i).1
    exact ⟨z, ((hL i).2 hz).1⟩
  let label : Fin b ↪ ChamberIndex P Q w :=
    ⟨fun i => ⟨L i, hlive i⟩,
      fun _ _ he => L.injective (congrArg Subtype.val he)⟩
  have horder (s : ChamberIndex P Q w) :=
    exists_actual_chamber_sector_order R D hχ hb E hE p q hpq r B hd F
      (fun i t u => (hF i t u).1) s.val s.property
  let orders : ChamberOrders F (fun i => (B i).positive) := fun s => Classical.choice (horder s)
  let capped (s : ChamberIndex P Q w) : Bool := decide (s ∈ range label)
  have hne (i : J) : P i ≠ Q i := fun h =>
    (hpq i).1 (circle_midpoint_injective R E hE (roundPoint_injective h))
  exact ⟨label, orders, capped, fun i _ hz => ((hL i).2 hz).2,
    fun s => by simp [capped],
    exists_chamberSourceDisk F hF hd (fun i => (B i).positive) hne orders capped⟩

end Bolza.CutMeshPlanarNormalActualChamberSourceDisk
