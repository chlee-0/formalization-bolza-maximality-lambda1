/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalForestStrips
public import Bolza.PaperSkeleton.BersDraft.CutMeshSideAdapter
import Bolza.CutMeshPlanarNormalSlots
import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalActualStrips

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open PaperSkeleton.BersDraft.CutMeshSideAdapter PaperSkeleton.BersDraft.CutMeshSideData
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder PaperSkeleton.BersDraft.CutTopologyCutCore
open PaperSkeleton.BersDraft.CutTopologyCWInputs PaperSkeleton.BersDraft.CutTopologyCoreEuler
open CutMeshPlanarNormalSlots CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalRim CutMeshPlanarNormalForestWindows CutMeshPlanarNormalForestStrips

/-- Choose the two surviving side occurrences for each actual forest label. -/
theorem exists_forest_slot_choices {v e f b : ℕ} (M : SurfaceMesh v e f b)
    (removed : Finset (Fin e)) :
    ∃ (p q : {a : Fin e // a ∈ forestEdges M removed} → RetainedSlot M removed),
      ∀ i, p i ≠ q i ∧ slotLabel (p i) = i.val ∧ slotLabel (q i) = i.val := by
  classical
  have h (a : {a : Fin e // a ∈ forestEdges M removed}) :
      ∃ p q : RetainedSlot M removed, p ≠ q ∧ slotLabel p = a.val ∧ slotLabel q = a.val := by
    obtain ⟨p, q, hpq, hslots⟩ := exists_pair_slots a.property
    have ha : a.val ∉ removed := (Finset.mem_sdiff.mp (mem_forestEdges.mp a.property).1).2
    have hp := (hslots p).mpr (Or.inl rfl)
    have hq := (hslots q).mpr (Or.inr rfl)
    let s : RetainedSlot M removed := ⟨p, fun hn => ha (by rw [← hp]; exact hn)⟩
    let t : RetainedSlot M removed := ⟨q, fun hn => ha (by rw [← hq]; exact hn)⟩
    exact ⟨s, t, fun he => hpq (congrArg Subtype.val he), hp, hq⟩
  choose p q hpair using h
  exact ⟨p, q, hpair⟩

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
variable {C : CutCore A} {k : Fin C.count} {K : PieceCW C k}

/-- The strip placement on the actual component uses only the equality-case
mesh and the marked-disk conclusion for its chosen dual tree. -/
theorem exists_actual_strips_of_upstream (T : SideMeshData C k K)
    {removed : Finset (Fin T.e)} (D : DualTree T.mesh Finset.univ removed)
    (hχ : eulerCount K.complex = -1) (hb : C.boundaryCount k = 3)
    (hd : MarkedDisk T.cells removed) :
    let J := {a : Fin T.e // a ∈ forestEdges T.mesh removed}
    ∃ (E : TreeCut T.cells removed ≃ₜ Disk)
      (hE : ∀ x : TreeCut T.cells removed, (E x).val ∈ sphere (0 : Plane) 1 ↔
        x ∈ retainedRim T.cells removed)
      (p q : J → RetainedSlot T.mesh removed) (δ : ℝ),
      (∀ i, p i ≠ q i ∧ slotLabel (p i) = i.val ∧ slotLabel (q i) = i.val) ∧
      0 < δ ∧ δ < 1 / 2 ∧
      let I := {u : EdgeDomain | |(edgeInterval u).val - 1 / 2| ≤ δ}
      ∃ S : J → Set ℂ,
        Pairwise (fun i j => Disjoint (S i) (S j)) ∧
        ∀ i, IsCompact (S i) ∧ Convex ℝ (S i) ∧ S i ⊆ closedBall (0 : ℂ) 1 ∧
          S i ∩ sphere (0 : ℂ) 1 =
            roundSlot T.cells E hE (p i) '' I ∪ roundSlot T.cells E hE (q i) '' I := by
  have hEuler : (T.v : ℤ) - (T.e : ℤ) + (T.f : ℤ) + (C.boundaryCount k : ℤ) = 2 := by
    rw [← sideEuler_eq T, hχ, hb] <;> rfl
  obtain ⟨E, hE⟩ := hd
  obtain ⟨p, q, hpair⟩ := exists_forest_slot_choices T.mesh removed
  obtain ⟨δ, hδ, hsmall, S, hdis, htrace⟩ := exists_trimmed_strips T.cells D hEuler E hE p q hpair
  exact ⟨E, hE, p, q, δ, hpair, hδ, hsmall, S, hdis, htrace⟩

end Bolza.CutMeshPlanarNormalActualStrips
