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

namespace Bolza.CutMeshPlanarNormalEndpointColors

open Set Metric Topology Convexity
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open CutMeshPlanarNormalRim CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalEndpoint
open CutMeshPlanarNormalBridgePartition CutMeshPlanarNormalBridgeParameters CutMeshPlanarNormalBridgeOverlap
open CutMeshPlanarNormalBridgeWitnesses CutMeshPlanarNormalMarkedCircle CutMeshPlanarNormalRoundPartition
open CutMeshPlanarNormalPairMidpoints CutMeshPlanarNormalSlotAngle CutMeshPlanarNormalForestWindows
open CutMeshPlanarNormalCircleChords CutMeshPlanarNormalChordLine CutMeshPlanarNormalSecantColors

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

private theorem endpoint_mem_bridgePart_true (R : CellRealization K M) (a : Fin e)
    (side : Fin v → Prop) (hzero : side (R.edgeCorner a 0)) (hone : ¬ side (R.edgeCorner a 1))
    (hs : ∀ p : RetainedSlot M removed, slotLabel p = a ∨
      (side (R.edgeCorner (slotLabel p) 0) ↔ side (R.edgeCorner (slotLabel p) 1)))
    (x : RimEnd M removed) : endPoint R x ∈ bridgePart R removed a side true ↔ side (endVertex R x) := by
  have hmem (bank : Bool) (h : side (endVertex R x) ↔ bank = true) :
      endPoint R x ∈ bridgePart R removed a side bank :=
    (mem_bridgePart R removed a side bank _).mpr
      ⟨x.1, StdSimplex.single x.2,
        (endpoint_mem_bridgeParameters R a side hzero hone _ (hs x.1) bank x.2).mpr h, rfl⟩
  constructor
  · intro hx
    by_contra h
    apply endpoint_off_bridge_midpoints R a x.1 x.2
    exact bridgeParts_overlap R removed a side hzero hone hs
      ⟨hx, hmem false ⟨fun hp => (h hp).elim, fun hf => Bool.noConfusion hf⟩⟩
  · intro hx
    exact hmem true ⟨fun _ => rfl, fun _ => hx⟩

/-- The same-side test of a round secant is the primal bridge color
test on actual cut-rim endpoints, with the original vertex labels. -/
theorem secant_sign_iff_endpoint_color (R : CellRealization K M)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p q : RetainedSlot M removed) (hpq : p ≠ q) (he : slotLabel p = slotLabel q)
    (ha : slotLabel p ∈ forestEdges M removed)
    (side : Fin v → Prop) (hzero : side (R.edgeCorner (slotLabel p) 0))
    (hone : ¬ side (R.edgeCorner (slotLabel p) 1))
    (hs : ∀ d : RetainedSlot M removed, slotLabel d = slotLabel p ∨
      (side (R.edgeCorner (slotLabel d) 0) ↔ side (R.edgeCorner (slotLabel d) 1)))
    (x y : RimEnd M removed) :
    let m := roundPoint ∘ circleMidpoint R E hE
    let z := fun a : RimEnd M removed => roundSlot R E hE a.1 (StdSimplex.single a.2)
    ((0 ≤ chordSide (m p) (m q) (z x)) ↔ (0 ≤ chordSide (m p) (m q) (z y))) ↔
      (side (endVertex R x) ↔ side (endVertex R y)) := by
  let a := slotLabel p
  let F := fromCircle R E
  let m := circleMidpoint R E hE
  let W := ({m p, m q} : Set UnitAddCircle)ᶜ
  let U := F ⁻¹' bridgePart R removed a side true
  let V := F ⁻¹' bridgePart R removed a side false
  let angle (x : RimEnd M removed) := slotAngle R E hE x.1 (StdSimplex.single x.2)
  letI cutT2 : T2Space (TreeCut R removed) := E.isEmbedding.t2Space
  have hmid (w : UnitAddCircle) :
      F w ∈ bridgeMidpoints R removed a ↔ w ∈ ({m p, m q} : Set UnitAddCircle) := by
    change F w ∈ bridgeMidpoints R removed (slotLabel p) ↔ _
    rw [bridge_midpoints_eq_pair R hpq he ha]
    simp only [mem_insert_iff, mem_singleton_iff]
    rw [← fromCircle_midpoint R E hE p, ← fromCircle_midpoint R E hE q]
    exact or_congr (fromCircle_injective R E).eq_iff (fromCircle_injective R E).eq_iff
  have hcover : W ⊆ U ∪ V := by
    intro w _
    change F w ∈ bridgePart R removed a side true ∪ bridgePart R removed a side false
    rw [bridgeParts_cover]
    exact fromCircle_on_rim R E hE w
  have hsep : ∀ w ∈ W, w ∈ U → w ∉ V := fun w hw hu hv =>
    hw ((hmid w).mp (bridgeParts_overlap R removed a side hzero hone hs ⟨hu, hv⟩))
  have hlift (bank : Bool) (h : ((retainedRim R removed \ bridgeMidpoints R removed a) ∩
      bridgePart R removed a side bank).Nonempty) : (W ∩ (F ⁻¹' bridgePart R removed a side bank)).Nonempty := by
    obtain ⟨z, hz, hpart⟩ := h
    let w := toCircle R E hE z hz.1
    have hw : F w = z := fromCircle_toCircle R E hE z hz.1
    refine ⟨w, fun hmem => hz.2 ?_, ?_⟩
    · have h := (hmid w).mpr hmem
      rwa [hw] at h
    · change F w ∈ bridgePart R removed a side bank
      rwa [hw]
  have hang (x : RimEnd M removed) : F (angle x) = endPoint R x := fromCircle_slotAngle R E hE _ _
  have hW (x : RimEnd M removed) : angle x ∈ W := by
    intro hx
    have h := (hmid (angle x)).mpr hx
    rw [hang] at h
    exact endpoint_off_bridge_midpoints R a x.1 x.2 h
  have hcol (x : RimEnd M removed) : angle x ∈ U ↔ side (endVertex R x) := by
    change F (angle x) ∈ bridgePart R removed a side true ↔ _
    rw [hang]
    exact endpoint_mem_bridgePart_true R a side hzero hone hs x
  obtain ⟨h₀, h₁⟩ := bridge_parts_nonempty R a ha side hzero hone
  have hm : m p ≠ m q := fun h => hpq (circle_midpoint_injective R E hE h)
  have hc := secant_sign_iff_same_color (U := U) (V := V) hm
    ((bridgePart_closed R removed a side true).preimage (fromCircle_continuous R E))
    ((bridgePart_closed R removed a side false).preimage (fromCircle_continuous R E))
    hcover hsep (hlift true h₀) (hlift false h₁) (hW x) (hW y)
  exact hc.trans ⟨fun h => (hcol x).symm.trans (h.trans (hcol y)),
    fun h => (hcol x).trans (h.trans (hcol y).symm)⟩

end Bolza.CutMeshPlanarNormalEndpointColors
