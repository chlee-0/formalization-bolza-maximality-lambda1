/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalSlotAngle
public import Bolza.CutMeshPlanarNormalSecantColors
import all Bolza.CutMeshPlanarNormalRoundPartition

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalPairedHalves

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open CutMeshPlanarNormalRim CutMeshPlanarNormalMarkedCircle CutMeshPlanarNormalSlotAngle
open CutMeshPlanarNormalBridgeParameters CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalBridgeOverlap CutMeshPlanarNormalBridgePartition
open CutMeshPlanarNormalBridgeWitnesses CutMeshPlanarNormalPairMidpoints
open CutMeshPlanarNormalRoundPartition CutMeshPlanarNormalCircleChords
open CutMeshPlanarNormalForestWindows CutMeshPlanarNormalChordLine CutMeshPlanarNormalSecantColors

local notation "edgeMidpoint" => CutMeshPlanarNormalBridgeParameters.midpoint

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

private theorem pair_slot_color_iff (R : CellRealization K M) (a : Fin e) (side : Fin v → Prop)
    (hzero : side (R.edgeCorner a 0)) (hone : ¬ side (R.edgeCorner a 1))
    (hslots : ∀ p : RetainedSlot M removed, slotLabel p = a ∨
      (side (R.edgeCorner (slotLabel p) 0) ↔ side (R.edgeCorner (slotLabel p) 1)))
    (p : RetainedSlot M removed) (hp : slotLabel p = a) (u : EdgeDomain)
    (hu : cutSide R removed p.val u ∉ bridgeMidpoints R removed a) :
    cutSide R removed p.val u ∈ bridgePart R removed a side true ↔ (edgeInterval u).val ≤ 1 / 2 := by
  constructor
  · intro h
    by_contra hc
    have hm : u ∈ bridgeParameters R a side false (slotLabel p) := by
      simpa [bridgeParameters, hp] using (le_of_not_ge hc)
    have hf := (mem_bridgePart R removed a side false _).mpr ⟨p, u, hm, rfl⟩
    exact hu (bridgeParts_overlap R removed a side hzero hone hslots ⟨h, hf⟩)
  · intro h
    have hm : u ∈ bridgeParameters R a side true (slotLabel p) := by
      simpa [bridgeParameters, hp] using h
    exact (mem_bridgePart R removed a side true _).mpr ⟨p, u, hm, rfl⟩

private theorem angle_off_pair (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p q s : RetainedSlot M removed) {u : EdgeDomain} (hu : u ≠ edgeMidpoint) :
    slotAngle R E hE s u ∈ ({circleMidpoint R E hE p, circleMidpoint R E hE q} : Set UnitAddCircle)ᶜ := by
  intro h
  rcases mem_insert_iff.mp h with h' | h'
  · have he := congrArg (fromCircle R E) h'
    rw [fromCircle_slotAngle, fromCircle_midpoint] at he
    exact hu ((cutSide_eq_midpoint_iff R D s p u).mp he).2
  · have he := congrArg (fromCircle R E) (mem_singleton_iff.mp h')
    rw [fromCircle_slotAngle, fromCircle_midpoint] at he
    exact hu ((cutSide_eq_midpoint_iff R D s q u).mp he).2

/-- The two actual slot parameters of one forest edge use the same
secant-side convention. In particular, the ends of each paired
half-window can be matched to the same level sign. -/
theorem paired_slot_secant_sign_iff (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (hχ : (v : ℤ) - (e : ℤ) + (f : ℤ) + (b : ℤ) = 2)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p q : RetainedSlot M removed) (hpq : p ≠ q) (he : slotLabel p = slotLabel q)
    (ha : slotLabel p ∈ forestEdges M removed) {u t : EdgeDomain}
    (hu : u ≠ edgeMidpoint) (ht : t ≠ edgeMidpoint) :
    let P := roundPoint (circleMidpoint R E hE p)
    let Q := roundPoint (circleMidpoint R E hE q)
    ((0 ≤ chordSide P Q (roundSlot R E hE p u)) ↔ (0 ≤ chordSide P Q (roundSlot R E hE q t))) ↔
      ((edgeInterval u).val ≤ 1 / 2 ↔ (edgeInterval t).val ≤ 1 / 2) := by
  let a := slotLabel p
  let F := fromCircle R E
  let m := circleMidpoint R E hE
  let W := ({m p, m q} : Set UnitAddCircle)ᶜ
  letI cutT2 : T2Space (TreeCut R removed) := E.isEmbedding.t2Space
  obtain ⟨side, hzero, hone, hslots, _⟩ := exists_bridge_rim_partition R D hχ a ha ⟨E, hE⟩
  let U := F ⁻¹' bridgePart R removed a side true
  let V := F ⁻¹' bridgePart R removed a side false
  have hmid (z : UnitAddCircle) :
      F z ∈ bridgeMidpoints R removed a ↔ z ∈ ({m p, m q} : Set UnitAddCircle) := by
    change fromCircle R E z ∈ bridgeMidpoints R removed (slotLabel p) ↔ _
    rw [bridge_midpoints_eq_pair R hpq he ha]
    simp only [mem_insert_iff, mem_singleton_iff]
    rw [← fromCircle_midpoint R E hE p, ← fromCircle_midpoint R E hE q]
    exact or_congr (fromCircle_injective R E).eq_iff (fromCircle_injective R E).eq_iff
  have hW (z : UnitAddCircle) : z ∈ W ↔ F z ∈ retainedRim R removed \ bridgeMidpoints R removed a :=
    ⟨fun hz => ⟨fromCircle_on_rim R E hE z, fun h => hz ((hmid z).mp h)⟩,
      fun hz h => hz.2 ((hmid z).mpr h)⟩
  have hcov : W ⊆ U ∪ V := by
    intro z hz
    change F z ∈ bridgePart R removed a side true ∪ bridgePart R removed a side false
    rw [bridgeParts_cover]
    exact ((hW z).mp hz).1
  have hsep : ∀ z ∈ W, z ∈ U → z ∉ V := by
    intro z hz hzU hzV
    exact ((hW z).mp hz).2 (bridgeParts_overlap R removed a side hzero hone hslots ⟨hzU, hzV⟩)
  have hpart (b : Bool) (h : ((retainedRim R removed \ bridgeMidpoints R removed a) ∩
      bridgePart R removed a side b).Nonempty) : (W ∩ (F ⁻¹' bridgePart R removed a side b)).Nonempty := by
    obtain ⟨x, hx, hxpart⟩ := h
    let z := toCircle R E hE x hx.1
    have htoval : F z = x := fromCircle_toCircle R E hE x hx.1
    refine ⟨z, (hW z).mpr ?_, ?_⟩
    · rw [htoval]
      exact hx
    · change F z ∈ bridgePart R removed a side b
      rw [htoval]
      exact hxpart
  obtain ⟨h₀, h₁⟩ := bridge_parts_nonempty R a ha side hzero hone
  have hpq' : m p ≠ m q := fun h => hpq (circle_midpoint_injective R E hE h)
  have huW := angle_off_pair R D E hE p q p hu
  have htW := angle_off_pair R D E hE p q q ht
  have hcolors := secant_sign_iff_same_color (U := U) (V := V) hpq'
    ((bridgePart_closed R removed a side true).preimage (fromCircle_continuous R E))
    ((bridgePart_closed R removed a side false).preimage (fromCircle_continuous R E))
    hcov hsep (hpart true h₀) (hpart false h₁) huW htW
  have hparam (s : RetainedSlot M removed) (hs : slotLabel s = a) (v : EdgeDomain)
      (hv : slotAngle R E hE s v ∈ W) :
      slotAngle R E hE s v ∈ U ↔ (edgeInterval v).val ≤ 1 / 2 := by
    change F (slotAngle R E hE s v) ∈ bridgePart R removed a side true ↔ _
    have hoff := ((hW _).mp hv).2
    change fromCircle R E (slotAngle R E hE s v) ∉ _ at hoff
    rw [fromCircle_slotAngle] at hoff
    change fromCircle R E (slotAngle R E hE s v) ∈ _ ↔ _
    rw [fromCircle_slotAngle]
    exact pair_slot_color_iff R a side hzero hone hslots s hs v hoff
  have hp' := hparam p rfl u huW
  have hq' := hparam q he.symm t htW
  exact hcolors.trans ⟨fun h => hp'.symm.trans (h.trans hq'),
    fun h => hp'.trans (h.trans hq'.symm)⟩

end Bolza.CutMeshPlanarNormalPairedHalves
