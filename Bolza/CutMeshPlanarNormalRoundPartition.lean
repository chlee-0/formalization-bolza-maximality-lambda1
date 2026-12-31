/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalMarkedCircle
public import Bolza.CutMeshPlanarNormalPairMidpoints
public import Bolza.CutMeshPlanarNormalBridgeDistinct

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalRoundPartition

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment
open PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedTransport
open PaperSkeleton.BersDraft.CutMeshEqualityPantsRoundRim
open CutMeshPlanarNormalRim CutMeshPlanarNormalMarkedCircle
open CutMeshPlanarNormalBridgeParameters CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalBridgeOverlap CutMeshPlanarNormalBridgePartition
open CutMeshPlanarNormalBridgeWitnesses CutMeshPlanarNormalBridgeDistinct
open CutMeshPlanarNormalPairMidpoints

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

private theorem fromCircle_injective (R : CellRealization K M) (E : TreeCut R removed ≃ₜ Disk) :
    Function.Injective (fromCircle R E) := by
  intro x y h
  change E.symm (rimPoint (rimCircle.symm x)) = E.symm (rimPoint (rimCircle.symm y)) at h
  have he := E.symm.injective h
  exact rimCircle.symm.injective (Subtype.ext (congrArg (fun z : Disk => z.val) he))

theorem circle_midpoint_injective (R : CellRealization K M) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed) :
    Function.Injective (circleMidpoint R E hE) := by
  intro p q h
  have H := congrArg (fromCircle R E) h
  simp only [fromCircle_midpoint] at H
  exact cut_midpoint_injective R H

/-- On the angular circle the actual bridge colors form a closed cover.
Outside the two specified midpoints the two colors are disjoint, and
each other paired edge has both midpoint occurrences in the same color. -/
theorem round_bridge_partition (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (hχ : (v : ℤ) - (e : ℤ) + (f : ℤ) + (b : ℤ) = 2)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p q : RetainedSlot M removed) (hpq : p ≠ q) (he : slotLabel p = slotLabel q)
    (ha : slotLabel p ∈ forestEdges M removed) :
    let m := circleMidpoint R E hE
    let W := ({m p, m q} : Set UnitAddCircle)ᶜ
    ∃ U V : Set UnitAddCircle, IsClosed U ∧ IsClosed V ∧ W ⊆ U ∪ V ∧
      (∀ z ∈ W, z ∈ U → z ∉ V) ∧ (W ∩ U).Nonempty ∧ (W ∩ V).Nonempty ∧
      ∀ (r s : RetainedSlot M removed), slotLabel r = slotLabel s → slotLabel r ≠ slotLabel p →
        (m r ∈ U ↔ m s ∈ U) := by
  let a := slotLabel p
  let m := circleMidpoint R E hE
  let W := ({m p, m q} : Set UnitAddCircle)ᶜ
  let F := fromCircle R E
  letI cutT2 : T2Space (TreeCut R removed) := E.isEmbedding.t2Space
  obtain ⟨side, hzero, hone, hslots, _⟩ := exists_bridge_rim_partition R D hχ a ha ⟨E, hE⟩
  have hmp (z : UnitAddCircle) :
      F z ∈ bridgeMidpoints R removed a ↔ z ∈ ({m p, m q} : Set UnitAddCircle) := by
    change F z ∈ bridgeMidpoints R removed (slotLabel p) ↔ z ∈ ({m p, m q} : Set UnitAddCircle)
    rw [bridge_midpoints_eq_pair R hpq he ha]
    simp only [mem_insert_iff, mem_singleton_iff]
    have hp : F z = cutSide R removed p.val midpoint ↔ z = m p := by
      have H : F (m p) = cutSide R removed p.val midpoint := fromCircle_midpoint R E hE p
      rw [← H]
      exact (fromCircle_injective R E).eq_iff
    have hq : F z = cutSide R removed q.val midpoint ↔ z = m q := by
      have H : F (m q) = cutSide R removed q.val midpoint := fromCircle_midpoint R E hE q
      rw [← H]
      exact (fromCircle_injective R E).eq_iff
    exact or_congr hp hq
  have hW (z : UnitAddCircle) : z ∈ W ↔ F z ∈ retainedRim R removed \ bridgeMidpoints R removed a :=
    ⟨fun hz => ⟨fromCircle_on_rim R E hE z, fun h => hz ((hmp z).mp h)⟩,
      fun hz h => hz.2 ((hmp z).mpr h)⟩
  have hpart (bank : Bool) (h : ((retainedRim R removed \ bridgeMidpoints R removed a) ∩
      bridgePart R removed a side bank).Nonempty) :
      (W ∩ (F ⁻¹' bridgePart R removed a side bank)).Nonempty := by
    obtain ⟨x, hx, hxPart⟩ := h
    let z := toCircle R E hE x hx.1
    have hz : F z = x := fromCircle_toCircle R E hE x hx.1
    refine ⟨z, (hW z).mpr ?_, ?_⟩
    · rw [hz]
      exact hx
    · change F z ∈ bridgePart R removed a side bank
      rw [hz]
      exact hxPart
  obtain ⟨h₀, h₁⟩ := bridge_parts_nonempty R a ha side hzero hone
  refine ⟨F ⁻¹' bridgePart R removed a side true, F ⁻¹' bridgePart R removed a side false,
    (bridgePart_closed R removed a side true).preimage (fromCircle_continuous R E),
    (bridgePart_closed R removed a side false).preimage (fromCircle_continuous R E),
    ?_, ?_, hpart true h₀, hpart false h₁, ?_⟩
  · intro z hz
    change F z ∈ bridgePart R removed a side true ∪ bridgePart R removed a side false
    rw [bridgeParts_cover]
    exact ((hW z).mp hz).1
  · intro z hz hu hv
    exact ((hW z).mp hz).2 (bridgeParts_overlap R removed a side hzero hone hslots ⟨hu, hv⟩)
  · intro r s hrs hne
    change F (m r) ∈ bridgePart R removed a side true ↔ F (m s) ∈ bridgePart R removed a side true
    simp only [F, m, fromCircle_midpoint]
    exact other_paired_midpoints_same_part R a side hzero hone hslots r s hrs hne

end Bolza.CutMeshPlanarNormalRoundPartition
