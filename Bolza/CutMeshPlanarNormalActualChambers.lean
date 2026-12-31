/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalActualStrips
public import Bolza.CutMeshPlanarNormalBandPlacement
public import Bolza.CutMeshPlanarNormalBandSlices
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsEndpointIncidence
import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalActualChambers

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshSideAdapter
open PaperSkeleton.BersDraft.CutMeshSideData PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEndpointIncidence
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder PaperSkeleton.BersDraft.CutTopologyCutCore
open PaperSkeleton.BersDraft.CutTopologyCWInputs PaperSkeleton.BersDraft.CutTopologyCoreEuler
open CutMeshPlanarNormalRim CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalMarkedCircle
open CutMeshPlanarNormalRoundPartition CutMeshPlanarNormalCircleChords
open CutMeshPlanarNormalForestChords CutMeshPlanarNormalActualStrips
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalBandPlacement
open CutMeshPlanarNormalBandSlices CutMeshPlanarNormalChordLine

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
variable {C : CutCore A} {k : Fin C.count} {K : PieceCW C k}

/-- Place parallel bands about the actual forest chords in the complementary
disk. The chamber theorem then applies to this same labelled family. -/
theorem exists_actual_chamber_bands (T : SideMeshData C k K)
    {removed : Finset (Fin T.e)} (D : DualTree T.mesh Finset.univ removed)
    (hχ : eulerCount K.complex = -1) (hb : C.boundaryCount k = 3) :
    let J := {a : Fin T.e // a ∈ forestEdges T.mesh removed}
    ∃ (E : TreeCut T.cells removed ≃ₜ Disk)
      (hE : ∀ x : TreeCut T.cells removed, (E x).val ∈ sphere (0 : Plane) 1 ↔
        x ∈ retainedRim T.cells removed)
      (p q : J → RetainedSlot T.mesh removed) (r : J → ℝ),
      (∀ i, p i ≠ q i ∧ slotLabel (p i) = i.val ∧ slotLabel (q i) = i.val) ∧
      (∀ i, 0 < r i) ∧
      let m := roundPoint ∘ circleMidpoint T.cells E hE
      (∀ i (t : ℝ), |t| ≤ r i → ∃ z ∈ ball (0 : ℂ) 1, chordSide (m (p i)) (m (q i)) z = t) ∧
      Pairwise fun i j =>
        Disjoint (closedBand (m (p i)) (m (q i)) (r i)) (closedBand (m (p j)) (m (q j)) (r j)) := by
  have hEuler : (T.v : ℤ) - (T.e : ℤ) + (T.f : ℤ) + (C.boundaryCount k : ℤ) = 2 := by
    rw [← sideEuler_eq T, hχ, hb] <;> rfl
  obtain ⟨E, hE⟩ := marked_disk T.cells D
  obtain ⟨p, q, hpq⟩ := exists_forest_slot_choices T.mesh removed
  let m := roundPoint ∘ circleMidpoint T.cells E hE
  have hne (i : {a : Fin T.e // a ∈ forestEdges T.mesh removed}) : m (p i) ≠ m (q i) :=
    fun h => (hpq i).1 (circle_midpoint_injective T.cells E hE (roundPoint_injective h))
  let J := {a : Fin T.e // a ∈ forestEdges T.mesh removed}
  have hpn (i : J) : ‖m (p i)‖ = 1 := roundPoint_norm _
  have hqn (i : J) : ‖m (q i)‖ = 1 := roundPoint_norm _
  obtain ⟨r, hr, hd⟩ := exists_disjoint_closed_bands (m ∘ p) (m ∘ q) hpn hqn hne
    (disjoint_forest_chords T.cells D hEuler E hE p q hpq)
  choose s hs hslice using fun i => exists_width_open_slices (hpn i) (hqn i) (hne i)
  let w (i : J) := min (r i) (s i)
  have hsub (i : J) : closedBand (m (p i)) (m (q i)) (w i) ⊆
      closedBand (m (p i)) (m (q i)) (r i) := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    change |chordSide (m (p i)) (m (q i)) z| ≤ r i
    have hwz : |chordSide (m (p i)) (m (q i)) z| ≤ w i := hz.2
    exact hwz.trans (min_le_left (r i) (s i))
  refine ⟨E, hE, p, q, w, hpq, fun i => lt_min (hr i) (hs i), ?_, ?_⟩
  · exact fun i t ht => hslice i t (ht.trans (min_le_right _ _))
  · intro i j hij
    exact (hd hij).mono (hsub i) (hsub j)

end Bolza.CutMeshPlanarNormalActualChambers
