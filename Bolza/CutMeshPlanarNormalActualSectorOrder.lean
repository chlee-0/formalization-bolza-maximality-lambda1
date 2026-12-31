/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalChamberSectorOrder
public import Bolza.CutMeshPlanarNormalWholeCuffChambers
import Bolza.CutMeshPlanarNormalRoundPartition

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalActualSectorOrder

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open CutMeshPlanarNormalRim CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalMarkedCircle
open CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalCircleChords CutMeshPlanarNormalChordLine
open CutMeshPlanarNormalChamberSectorOrder CutMeshPlanarNormalChamberRunPasting
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalWholeCuffChambers CutMeshPlanarNormalRoundPartition

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

/-- The actual banded cut disk with at least two cuffs has a nonempty
set of middle marks on every nonempty chamber frontier. -/
theorem exists_actual_chamber_sector_order (R : CellRealization K M)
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
    let w (i : J) := (B i).width
    (Pairwise fun i j => Disjoint (closedBand (P i) (Q i) (w i)) (closedBand (P j) (Q j) (w j))) →
    ∀ (F : ∀ i : J, (LevelInterval (w i) × unitInterval) ≃ₜ ↥(closedBand (P i) (Q i) (w i)))
      (hF : ∀ i t u, chordSide (P i) (Q i) (F i (t, u)).val = t.val)
      (s : J → Bool), (strictChamber P Q w s).Nonempty →
      Nonempty (ChamberSectorOrder (closure (strictChamber P Q w s))
        (chamberMiddleEnds F (fun i => (B i).positive) s)) := by
  classical
  intro J m P Q w hd F hF s hs
  obtain ⟨L, _⟩ := whole_cuffs_in_distinct_chambers R D hχ E hE p q hpq r B
  have hJ : Nonempty J := by
    by_contra hn
    let i : Fin b := ⟨0, by omega⟩
    let j : Fin b := ⟨1, hb⟩
    have he : L i = L j := funext (fun k => (hn ⟨k⟩).elim)
    have hval : (0 : ℕ) = 1 := congrArg (fun x : Fin b => x.val) (L.injective he)
    exact zero_ne_one hval
  obtain ⟨i₀⟩ := hJ
  have hne (i : J) : P i ≠ Q i := fun h =>
    (hpq i).1 (circle_midpoint_injective R E hE (roundPoint_injective h))
  exact exists_banded_chamber_sector_order F hF hd (fun i => (B i).positive) hne s hs i₀
    (mem_sphere_zero_iff_norm.mpr (roundPoint_norm _))

end Bolza.CutMeshPlanarNormalActualSectorOrder
