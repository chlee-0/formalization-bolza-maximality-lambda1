/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsActualRimFamily
public import Bolza.G4AnnulusTreeCutEndpointEquivalence
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRadialClass
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedEndpointGlue

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsActualRimComparison

open Set Model Geodesics
open CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCWInputs CutTopologyCoreEuler
open CutMeshSideData CutMeshDualTree CutMeshEqualityPantsDisk CutMeshEqualityPantsEdgeInterval
open CutMeshEqualityPantsActualSource CutMeshEqualityPantsActualRimFamily CutMeshEqualityPantsRetainedSlots
open CutMeshEqualityPantsMarkedEndpointGlue CutMeshEqualityPantsRadialClass
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalNormalizedChamberDisk
open G4AnnulusTreeCutEndpointEquivalence

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
variable {C : CutCore A} {k : Fin C.count} {K : PieceCW C k}
variable {T : SideMeshData C k K} {removed : Finset (Fin T.e)}
variable {B : ActualBandCharts T removed}
variable {orders : ChamberOrders B.rect (fun i => (B.window i).positive)}
variable {capped : ActualChamber B → Bool} {S : ChamberSourceDisk B.rect_rim orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}
variable {N : NormalizedChamberDisk S g hm}
variable {label : Fin (C.boundaryCount k) ↪ ActualChamber B}

/-- The sibling endpoint readout on the actual retained arcs is the
only input to the original rim transport beyond the checked slot data. -/
theorem exists_actual_rim_comparison (D : DualTree T.mesh Finset.univ removed) (W : ActualRimFamily N label)
    (hc : ∀ i, capped (label i) = true)
    (hEndpoint : TreeCutEndpointEquivalence T.cells (retainedArc D W)) :
    ∃ J : TreeCut T.cells removed ≃ₜ N.Source,
      (∀ (p : RetainedSlot T.mesh removed) (t : unitInterval), J (cutSide T.cells removed p.val (edgeInterval.symm t)) = retainedArc D W p t) := by
  exact exists_treeCut_comparison_of_endpoint_equiv T.cells D B.disk B.rim N.disk (retainedArc D W)
    (fun p => (retainedArc_properties D W p).2.2)
    (fun p => (retainedArc_properties D W p).1)
    (fun p => (retainedArc_properties D W p).2.1)
    (retainedArc_open_separated D W hc) hEndpoint

def actualMarkedForestArcs (D : DualTree T.mesh Finset.univ removed) (W : ActualRimFamily N label)
    (J : TreeCut T.cells removed ≃ₜ N.Source)
    (hJ : ∀ (p : RetainedSlot T.mesh removed) (t : unitInterval),
      J (cutSide T.cells removed p.val (edgeInterval.symm t)) = retainedArc D W p t) :
    MarkedForestArcs T.cells J where
  slot := actualForestSlot B
  forest := fun i bit => (actualForestSlot_label B i bit).symm ▸ i.property
  sameLabel := fun i bit => (actualForestSlot_label B i bit).trans (actualForestSlot_label B i (!bit)).symm
  levels := fun i => (B.window i).levels
  arc := W.forest
  trace := fun i bit t => (hJ (actualForestSlot B i bit) t).trans (congrFun (retainedArc_forest D W i bit) t)

/-- Uniform endpoint readout for the actual charts selected on a
realized mesh, in the original retained-slot parameters. -/
def ActualMeshEndpointReadout : Prop :=
  ∀ {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
    {C : CutCore A} {k : Fin C.count} {K : PieceCW C k}
    (T : SideMeshData C k K) (_ : eulerCount K.complex = -1) (_ : C.boundaryCount k = 3)
    {removed : Finset (Fin T.e)} (D : DualTree T.mesh Finset.univ removed)
    (B : ActualBandCharts T removed) {orders : ChamberOrders B.rect (fun i => (B.window i).positive)}
    {capped : ActualChamber B → Bool} {S : ChamberSourceDisk B.rect_rim orders capped}
    {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}
    {N : NormalizedChamberDisk S g hm} (label : Fin (C.boundaryCount k) ↪ ActualChamber B),
    (∀ j, Continuous (g j)) → (∀ s, capped s = true ↔ s ∈ range label) →
    ∀ W : ActualRimFamily N label, TreeCutEndpointEquivalence T.cells (retainedArc D W)

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsActualRimComparison
