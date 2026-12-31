/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusActualForestTail
public import Bolza.CutMeshPlanarNormalTailChambers
import all Bolza.G4AnnulusForestFlagPlacement
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorContactsWave44
import Bolza.CutMeshPlanarNormalRoundPartition
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusActualTailFrontier

open Set Metric Topology
open PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshSideData PaperSkeleton.BersDraft.CutMeshDualTree
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder PaperSkeleton.BersDraft.CutTopologyCutCore
open PaperSkeleton.BersDraft.CutTopologyCWInputs PaperSkeleton.BersDraft.CutMeshEqualityPantsActualSource
open PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorContactsWave44
open CutMeshPlanarNormalBandAttachmentFibres CutMeshPlanarNormalBandDepth CutMeshPlanarNormalBandHalfPatches
open CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalBandSourceDisk
open CutMeshPlanarNormalChamberFrontier CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalCircleChords CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalFiniteDiskAssembly CutMeshPlanarNormalForestWindows
open CutMeshPlanarNormalMarkedCircle CutMeshPlanarNormalNormalizedChamberDisk
open CutMeshPlanarNormalRoundPartition CutMeshPlanarNormalSourceDiskForestWindow
open CutMeshPlanarNormalSphereCapInversion CutMeshPlanarNormalTailChambers
open G4AnnulusActualForestBank G4AnnulusActualForestTail G4AnnulusForestFlagPlacement
open G4AnnulusForestSlotCoordinates G4AnnulusNormalizedRadialSide

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
variable {C : CutCore A} {k : Fin C.count} {K : PieceCW C k}
variable {T : SideMeshData C k K} {removed : Finset (Fin T.e)}
variable {B : ActualBandCharts T removed}
variable {orders : ChamberOrders B.rect (fun i => (B.window i).positive)}
variable {capped : CutMeshPlanarNormalAllChamberArcs.ChamberIndex
    (fun i => roundPoint (circleMidpoint T.cells B.disk B.rim (B.left i)))
    (fun i => roundPoint (circleMidpoint T.cells B.disk B.rim (B.right i)))
    (fun i => (B.window i).width) → Bool}
variable {S : ChamberSourceDisk B.rect_rim orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}
variable {N : NormalizedChamberDisk S g hm}

private theorem tail_in_closed_chamber {ι : Type} {p q : ι → ℂ} {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) (s : ι → Bool) (f : unitInterval → ℂ) (hc : Continuous f)
    (hstart : f 0 ∈ closure (strictChamber p q r s))
    (hopen : ∀ t, t ≠ 0 → f t ∈ closedBall (0 : ℂ) 1 \ ⋃ i, closedBand (p i) (q i) (r i))
    (t : unitInterval) : f t ∈ closure (strictChamber p q r s) := by
  by_cases ht : t = 0
  · exact ht.symm ▸ hstart
  let U := Ioc (0 : unitInterval) 1
  have hsub : f '' U ⊆ closedBall (0 : ℂ) 1 \ ⋃ i, closedBand (p i) (q i) (r i) := by
    rintro _ ⟨v, hv, rfl⟩
    exact hopen v (ne_of_gt hv.1)
  have hzero : (0 : unitInterval) ∈ closure U := by
    change (0 : unitInterval) ∈ closure (Ioc (0 : unitInterval) 1)
    rw [closure_Ioc zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  have hlim : f 0 ∈ closure (f '' U) :=
    image_closure_subset_closure_image hc (mem_image_of_mem f hzero)
  have htU : t ∈ U := ⟨lt_of_le_of_ne (show (0 : unitInterval) ≤ t from t.property.1)
    (fun he => ht he.symm), t.property.2⟩
  exact subset_closure (preconnected_patch_reaches_chamber p q r hr
    (isPreconnected_Ioc.image f hc.continuousOn) hsub (mem_image_of_mem f htU) hlim hstart)

/-- The actual closed rim tail stays on the frontier selected by its
matched transverse half-side, including its original endpoint. -/
theorem actualForestTail_on_sector_frontier (D : DualTree T.mesh Finset.univ removed)
    (i : MeshBand T removed) (right : Bool)
    (W : ForestSlot N i (bankBit B i right) (B.window i).levels) (side : Bool) (t : unitInterval) :
    (actualForestTail B i right side t).val ∈ frontier (closure (strictChamber
      (fun i => roundPoint (circleMidpoint T.cells B.disk B.rim (B.left i)))
      (fun i => roundPoint (circleMidpoint T.cells B.disk B.rim (B.right i)))
      (fun i => (B.window i).width) (W.sector side).1.val)) := by
  let p := fun i => roundPoint (circleMidpoint T.cells B.disk B.rim (B.left i))
  let q := fun i => roundPoint (circleMidpoint T.cells B.disk B.rim (B.right i))
  let r := fun i => (B.window i).width
  let bit := bankBit B i right
  let j := W.sector side
  let l := (B.window i).levels.symm (tailCorner side)
  have hpq (i : MeshBand T removed) : p i ≠ q i := fun he =>
    (B.pairs i).1 (circle_midpoint_injective T.cells B.disk B.rim (roundPoint_injective he))
  have h := W.corner side
  change radialSide N j (W.angle side) 1 =
    familyBasePoint N.attach (bandMiddleSource B.rect i bit l) at h
  have hbase : S.attach.baseArc j (W.angle side) = bandMiddleSource B.rect i bit l :=
    ((normalizedSector_band_contact N j (bandMiddleSource B.rect i bit l) 1 (W.angle side)).mp h.symm).2.symm
  have hmid : (B.rect i (l, bandMiddle)).val ∈ frontier (closure (strictChamber p q r j.1.val)) := by
    have hproj := S.projection j (W.angle side)
    rw [hbase, attachedBand_middle_image] at hproj
    exact (OnePoint.coe_eq_coe.mp hproj).symm ▸
      ((orders j.1).chart (PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval.circlePoint
        (S.angleChart j (W.angle side)).val)).property
  have hstart : (actualForestTail B i right side 0).val ∈ closure (strictChamber p q r j.1.val) := by
    rw [actualForestTail_corner]
    change (B.rect i (l, bandDepth bit 0)).val ∈ closure (strictChamber p q r j.1.val)
    have hz := frontier_subset_closure (transverse_at_middle_on_frontier
      (fun i => (B.window i).positive) B.rect_rim B.level B.disjoint hpq j.1 i l hmid (bandDepth bit 0))
    rw [closure_closure] at hz
    exact hz
  have hclose := tail_in_closed_chamber (p := p) (q := q) (r := r)
    (fun i => (B.window i).positive) j.1.val
    (fun t => (actualForestTail B i right side t).val)
    (continuous_subtypeVal.comp (actualForestTail_continuous B i right side)) hstart
    (fun t ht => ⟨sphere_subset_closedBall (actualForestTail_rim B i right side t), fun hin => by
      obtain ⟨k, hk⟩ := mem_iUnion.mp hin
      exact actualForestTail_off_bands B D i right side ht k hk⟩) t
  change (actualForestTail B i right side t).val ∈ frontier (closure (strictChamber p q r j.1.val))
  rw [closure_strictChamber_eq_weak p q r j.1.val j.1.property] at hclose ⊢
  rw [frontier_weakChamber p q r j.1.val hpq]
  exact ⟨hclose, Or.inl (actualForestTail_rim B i right side t)⟩

end Bolza.G4AnnulusActualTailFrontier
