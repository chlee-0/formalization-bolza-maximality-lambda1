/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsActualRimComparison
import Bolza.G4AnnulusActualEndpoint
import all Bolza.G4AnnulusActualForestBank
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsEndpointReadout

open Set Convexity Model Geodesics
open CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCWInputs
open CutMeshSideData CutMeshDualTree CutMeshEqualityPantsEdgeInterval
open CutMeshEqualityPantsActualSource CutMeshEqualityPantsRetainedSlots
open CutMeshEqualityPantsActualRimFamily CutMeshEqualityPantsActualRimComparison
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalChamberSourceDisk CutMeshPlanarNormalNormalizedChamberDisk
open G4AnnulusActualEndpoint G4AnnulusActualForestBank G4AnnulusTreeCutEndpointEquivalence

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
variable {C : CutCore A} {k : Fin C.count} {K : PieceCW C k}
variable {T : SideMeshData C k K} {removed : Finset (Fin T.e)}
variable {B : ActualBandCharts T removed}
variable {orders : ChamberOrders B.rect (fun i => (B.window i).positive)}
variable {capped : ActualChamber B → Bool} {S : ChamberSourceDisk B.rect_rim orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}
variable {N : NormalizedChamberDisk S g hm}
variable {label : Fin (C.boundaryCount k) ↪ ActualChamber B}

private def bankRight (B : ActualBandCharts T removed) (i : MeshBand T removed) (bit : Bool) : Bool := by
  classical
  exact if B.leftSide i = 0 then bit else !bit

private theorem bankSlot_at_bit (B : ActualBandCharts T removed) (i : MeshBand T removed)
    (right : Bool) :
    actualForestSlot B i (bankBit B i right) = bankSlot B i right ∧
      bankRight B i (bankBit B i right) = right := by
  classical
  by_cases h : B.leftSide i = 0
  · have hr : B.rightSide i ≠ 0 := fun he => (B.sides i).2.2 (h.trans he.symm)
    cases right <;> simp [actualForestSlot, bankSlot, bankRight, bankBit, rimSide, h, hr]
  · have hl : B.leftSide i = 1 := (B.sides i).1.resolve_left h
    have hr : B.rightSide i = 0 := (B.sides i).2.1.resolve_right (fun he => (B.sides i).2.2 (hl.trans he.symm))
    cases right <;> simp [actualForestSlot, bankSlot, bankRight, bankBit, rimSide, h, hr]

/-- The endpoint readout uses the two native bank parameters.
The cuff coordinates already have their native parameter. -/
private def slotParameter (B : ActualBandCharts T removed) :
    RetainedSlotIndex T removed → unitInterval ≃ₜ unitInterval
  | .inl j => bankMap B j.1 (bankRight B j.1 j.2)
  | .inr _ => Homeomorph.refl _

private theorem slotParameter_end (B : ActualBandCharts T removed)
    (i : RetainedSlotIndex T removed) (side : Bool) :
    slotParameter B i (if side then 1 else 0) = if side then 1 else 0 := by
  cases i with
  | inl j => exact bankMap_end B j.1 (bankRight B j.1 j.2) side
  | inr _ => rfl

private def readoutArc (D : DualTree T.mesh Finset.univ removed) (W : ActualRimFamily N label)
    (a : RetainedSlot T.mesh removed) (t : unitInterval) : N.Source :=
  retainedArc D W a (slotParameter B ((actualSlotEquiv D W).symm a) t)

private theorem readoutArc_bank (D : DualTree T.mesh Finset.univ removed) (W : ActualRimFamily N label)
    (i : MeshBand T removed) (right : Bool) (t : unitInterval) :
    readoutArc D W (bankSlot B i right) t =
      (W.forest i (bankBit B i right)).arc (bankMap B i right t) := by
  obtain ⟨hslot, hright⟩ := bankSlot_at_bit B i right
  have hindex : (actualSlotEquiv D W).symm (bankSlot B i right) = Sum.inl (i, bankBit B i right) := by
    apply (actualSlotEquiv D W).injective
    rw [Equiv.apply_symm_apply]
    exact hslot.symm
  unfold readoutArc
  rw [hindex]
  change retainedArc D W (bankSlot B i right) (bankMap B i (bankRight B i (bankBit B i right)) t) = _
  rw [hright, ← hslot, retainedArc_forest]

private theorem readoutArc_cuff (D : DualTree T.mesh Finset.univ removed) (W : ActualRimFamily N label)
    (i : CutMeshIncidenceCounts.BoundaryIndex T.mesh) (t : unitInterval) :
    readoutArc D W (actualCuffSlot W i) t = cuffArc W i t := by
  unfold readoutArc
  change retainedArc D W (actualCuffSlot W i)
    (slotParameter B ((actualSlotEquiv D W).symm (actualSlotEquiv D W (Sum.inr i))) t) = _
  rw [Equiv.symm_apply_apply, retainedArc_cuff] <;> rfl

private theorem readoutArc_flag (D : DualTree T.mesh Finset.univ removed) (W : ActualRimFamily N label)
    (a : RetainedSlot T.mesh removed) (j : Fin 2) :
    readoutArc D W a (edgeInterval (StdSimplex.single j)) =
      retainedArc D W a (edgeInterval (StdSimplex.single j)) := by
  let i := (actualSlotEquiv D W).symm a
  have h (side : Bool) :
      slotParameter B i (edgeInterval (StdSimplex.single (if side then 1 else 0))) =
        edgeInterval (StdSimplex.single (if side then 1 else 0)) := by
    cases side
    · change slotParameter B i (edgeInterval (StdSimplex.single 0)) = edgeInterval (StdSimplex.single 0)
      rw [edgeInterval_single_zero]
      exact slotParameter_end B i false
    · change slotParameter B i (edgeInterval (StdSimplex.single 1)) = edgeInterval (StdSimplex.single 1)
      rw [edgeInterval_single_one]
      exact slotParameter_end B i true
  apply congrArg (retainedArc D W a)
  fin_cases j
  · exact h false
  · exact h true

/-- Transfer the actual endpoint equivalence to the common sewing
coordinate. The bank reparametrizations fix both original flags. -/
theorem retainedArc_endpoint_equivalence (D : DualTree T.mesh Finset.univ removed)
    (W : ActualRimFamily N label) (hcap : ∀ s, capped s = true ↔ s ∈ range label) :
    TreeCutEndpointEquivalence T.cells (retainedArc D W) := by
  have h := actualTreeCutEndpointEquivalence label W.cuff D hcap W.forest (readoutArc D W)
    (readoutArc_bank D W) (fun b a t => readoutArc_cuff D W ⟨b, a⟩ t)
  intro p q i j
  simpa only [readoutArc_flag D W] using h p q i j

/-- Supply the endpoint readout for every marked equality mesh
selected by the checked classification. -/
theorem actualMeshEndpointReadout : ActualMeshEndpointReadout := by
  intro X c A C k K T hχ hb removed D B orders capped S g hm N label hg hcap W
  exact retainedArc_endpoint_equivalence D W hcap

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsEndpointReadout
