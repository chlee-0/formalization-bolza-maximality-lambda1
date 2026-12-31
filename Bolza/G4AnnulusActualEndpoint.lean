/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusActualForestPlacement
public import Bolza.G4AnnulusEndpointOfPlacedFlags
import Bolza.G4AnnulusCuffMidpointReadout
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusActualEndpoint

open Set
open PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshSideData PaperSkeleton.BersDraft.CutMeshDualTree
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder PaperSkeleton.BersDraft.CutTopologyCutCore
open PaperSkeleton.BersDraft.CutTopologyCWInputs PaperSkeleton.BersDraft.CutMeshEqualityPantsActualSource
open CutMeshPlanarNormalAllChamberArcs
open CutMeshPlanarNormalBandWindowMatch
open CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalCircleChords CutMeshPlanarNormalForestWindows CutMeshPlanarNormalMarkedCircle CutMeshPlanarNormalNormalizedChamberDisk
open G4AnnulusActualCuffReadout G4AnnulusActualForestBank G4AnnulusActualForestTail
open G4AnnulusForestSlotCoordinates
open G4AnnulusSectorRimProjection G4AnnulusSectorRimUnique G4AnnulusSectorTurn

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
variable {C : CutCore A} {k : Fin C.count} {K : PieceCW C k}
variable {T : SideMeshData C k K} {removed : Finset (Fin T.e)}
variable {B : ActualBandCharts T removed}
variable {orders : ChamberOrders B.rect (fun i => (B.window i).positive)}
variable {capped : ChamberIndex
    (fun i => roundPoint (circleMidpoint T.cells B.disk B.rim (B.left i)))
    (fun i => roundPoint (circleMidpoint T.cells B.disk B.rim (B.right i)))
    (fun i => (B.window i).width) → Bool}
variable {S : ChamberSourceDisk B.rect_rim orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}
variable {N : NormalizedChamberDisk S g hm}

open Convexity
open CutMeshPlanarNormalEndpoint
open G4AnnulusNormalizedRadialSide G4AnnulusSectorTreeCutRim

open PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open CutMeshPlanarNormalBridgeParameters
open G4AnnulusBandRimRetraction
open G4AnnulusActualForestPlacement G4AnnulusCuffFlagReadout G4AnnulusCuffMidpointReadout
open G4AnnulusEndpointOfPlacedFlags G4AnnulusTreeCutEndpointEquivalence

variable (label : Fin (C.boundaryCount k) ↪ ChamberIndex
    (fun i => roundPoint (circleMidpoint T.cells B.disk B.rim (B.left i)))
    (fun i => roundPoint (circleMidpoint T.cells B.disk B.rim (B.right i)))
    (fun i => (B.window i).width))
variable (U : ∀ b, ActualPantsCuffRim N b (label b))

private theorem actualCuffMidpoint_readout (D : DualTree T.mesh Finset.univ removed)
    (j : ChamberSector orders) (t : unitInterval) (slot : RetainedSlot T.mesh removed)
    (hs : slotLabel slot ∉ forestEdges T.mesh removed)
    (he : (bandRetraction B.rect (S.attach.baseArc j t)).val =
      roundSlot T.cells B.disk B.rim slot midpoint) :
    ∃ b, j.1 = label b ∧ ∃ a,
      (sectorTurn (orders j.1).marks j.2 ∘ S.angleChart j) t ∈ Ioo ((U b).left a) ((U b).right a) := by
  obtain ⟨b, a, ha⟩ := retained_nonforest_slot_in_cuff_family D (fun b => (U b).slot)
    (fun b => (U b).slot_label) slot hs
  let z := roundSlot T.cells B.disk B.rim slot midpoint
  let j' : ChamberSector orders := ⟨label b, (U b).sector a⟩
  let t' := (U b).param a (edgeInterval midpoint)
  have hz : z ∈ Metric.sphere (0 : ℂ) 1 := roundSlot_mem_sphere T.cells B.disk B.rim slot _
  have hb := nonforest_roundSlot_off_bands (B := B) slot hs (edgeInterval midpoint)
  simp only [edgeInterval.symm_apply_apply] at hb
  have hfront : sectorFrontPoint S j' t' = z := by
    unfold sectorFrontPoint
    have h := (U b).outside a (edgeInterval midpoint)
    rw [edgeInterval.symm_apply_apply, ha] at h
    exact h
  obtain ⟨hj, ht⟩ := sector_retraction_unique_off_bands S B.level hz hb he
    (sector_retraction_at_round_point S j' t' hz hfront)
  refine ⟨b, congrArg Sigma.fst hj, a, ?_⟩
  rw [hj, ht]
  have hreg := actualCuff_param_regular D (U b) a
  exact cuffSlot_midpoint_in_open_angle S j' ((U b).param a) hreg.1 hreg.2
    ((U b).left a) ((U b).right a) ((U b).angle_range a)

private theorem actualFlags_placed (D : DualTree T.mesh Finset.univ removed)
    (hcap : ∀ s, capped s = true ↔ s ∈ range label)
    (W : ∀ i bit, ForestSlot N i bit (B.window i).levels)
    (arc : RetainedSlot T.mesh removed → unitInterval → N.Source)
    (hbank : ∀ i right t, arc (bankSlot B i right) t =
      (W i (bankBit B i right)).arc (bankMap B i right t))
    (hcuff : ∀ b a t, arc ((U b).slot a) t =
      radialSide N ⟨label b, (U b).sector a⟩ ((U b).param a t) 0)
    (x : RimEnd T.mesh removed) :
    ∃ (j : ChamberSector orders) (u : unitInterval),
      sectorTreeCutRim T.cells B.disk S B.level j u = endPoint T.cells x ∧
        arc x.1 (edgeInterval (StdSimplex.single x.2)) = radialSide N j u 0 := by
  obtain ⟨slot, e⟩ := x
  by_cases hs : slotLabel slot ∈ forestEdges T.mesh removed
  · obtain ⟨i, right, hi⟩ := forestSlot_in_bank_family B slot hs
    subst slot
    have hflag (side : Bool) :
        ∃ (j : ChamberSector orders) (u : unitInterval),
          sectorTreeCutRim T.cells B.disk S B.level j u =
            endPoint T.cells (bankSlot B i right, if side then 1 else 0) ∧
          arc (bankSlot B i right) (edgeInterval (StdSimplex.single (if side then 1 else 0))) =
            radialSide N j u 0 := by
      obtain ⟨u, hu, hArc⟩ := actualForestFlag_placement D label hcap U i right side (W i (bankBit B i right))
      refine ⟨(W i (bankBit B i right)).sector side, u, hu, ?_⟩
      rw [hbank]
      cases side
      · change (W i (bankBit B i right)).arc (bankMap B i right (edgeInterval (StdSimplex.single 0))) = _
        rw [edgeInterval_single_zero, show bankMap B i right 0 = 0 from bankMap_end B i right false]
        exact hArc.symm
      · change (W i (bankBit B i right)).arc (bankMap B i right (edgeInterval (StdSimplex.single 1))) = _
        rw [edgeInterval_single_one, show bankMap B i right 1 = 1 from bankMap_end B i right true]
        exact hArc.symm
    fin_cases e
    · exact hflag false
    · exact hflag true
  · obtain ⟨b, a, ha⟩ := retained_nonforest_slot_in_cuff_family D (fun b => (U b).slot)
      (fun b => (U b).slot_label) slot hs
    subst slot
    refine ⟨⟨label b, (U b).sector a⟩, (U b).param a (edgeInterval (StdSimplex.single e)), ?_, hcuff b a _⟩
    exact cuffSlot_retracted_flag B.rim S B.level ⟨label b, (U b).sector a⟩ ((U b).param a)
      ((U b).slot a) ((U b).outside a) e

/-- The actual retained forest and cuff arcs identify exactly the
original tree-cut endpoints. The equations specify their original
parametrizations on the common normalized source disk. -/
theorem actualTreeCutEndpointEquivalence (D : DualTree T.mesh Finset.univ removed)
    (hcap : ∀ s, capped s = true ↔ s ∈ range label)
    (W : ∀ i bit, ForestSlot N i bit (B.window i).levels)
    (arc : RetainedSlot T.mesh removed → unitInterval → N.Source)
    (hbank : ∀ i right t, arc (bankSlot B i right) t =
      (W i (bankBit B i right)).arc (bankMap B i right t))
    (hcuff : ∀ b a t, arc ((U b).slot a) t =
      radialSide N ⟨label b, (U b).sector a⟩ ((U b).param a t) 0) :
    TreeCutEndpointEquivalence T.cells arc := by
  refine treeCutEndpointEquivalence_of_placed_flags N D B.rim B.level B.disjoint
    B.left B.right B.width B.window (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    label (fun b => (U b).left) (fun b => (U b).right) (fun b => (U b).lt) hcap ?_
    (actualForestMidpoint_readout B) (actualCuffMidpoint_readout label U D) arc
    (actualFlags_placed label U D hcap W arc hbank hcuff)
  rintro b ⟨s, j⟩ h
  change s = label b at h
  subst s
  exact (U b).compression j

end Bolza.G4AnnulusActualEndpoint
