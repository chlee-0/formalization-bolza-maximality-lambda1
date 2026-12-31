/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRetainedSlots
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsInnerCuffParameter
import Bolza.G4AnnulusCuffSlotSeparation
import Bolza.G4AnnulusMixedSlotSeparation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsActualRimFamily

open Set Metric Function Topology Model Geodesics
open ThinPartFermi (Plane)
open CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCWInputs
open CutMeshSideData CutMeshDualTree CutMeshIncidenceCounts CutMeshEqualityPantsEdgeInterval
open CutMeshEqualityPantsCircleInterval CutMeshEqualityPantsActualSource
open CutMeshEqualityPantsRetainedSlots CutMeshEqualityPantsInnerCuffParameter
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalCuffAngularLength CutMeshPlanarNormalCuffIndex
open CutMeshPlanarNormalChamberSourceDisk CutMeshPlanarNormalCircleChords CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalRim CutMeshPlanarNormalForestWindows CutMeshPlanarNormalMarkedCircle
open CutMeshPlanarNormalNormalizedChamberDisk
open G4AnnulusCuffSlotSeparation G4AnnulusForestSlotCoordinates G4AnnulusForestSlotSeparation
open G4AnnulusMixedSlotSeparation G4AnnulusNormalizedRadialSide G4AnnulusSectorTurn G4AnnulusSlotIncidence

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
variable {C : CutCore A} {k : Fin C.count} {K : PieceCW C k}
variable {T : SideMeshData C k K} {removed : Finset (Fin T.e)}

abbrev bandStart (B : ActualBandCharts T removed) (i : MeshBand T removed) : ℂ :=
  roundPoint (circleMidpoint T.cells B.disk B.rim (B.left i))

abbrev bandEnd (B : ActualBandCharts T removed) (i : MeshBand T removed) : ℂ :=
  roundPoint (circleMidpoint T.cells B.disk B.rim (B.right i))

abbrev bandRadius (B : ActualBandCharts T removed) (i : MeshBand T removed) : ℝ :=
  (B.window i).width

abbrev ActualChamber (B : ActualBandCharts T removed) :=
  ChamberIndex (bandStart B) (bandEnd B) (bandRadius B)

variable {B : ActualBandCharts T removed}
variable {orders : ChamberOrders B.rect (fun i => (B.window i).positive)}
variable {capped : ActualChamber B → Bool} {S : ChamberSourceDisk B.rect_rim orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}
variable {N : NormalizedChamberDisk S g hm}

/-- The actual arcs all use the same normalized disk and keep the
parameter of each retained side. -/
structure ActualRimFamily (N : NormalizedChamberDisk S g hm)
    (label : Fin (C.boundaryCount k) ↪ ActualChamber B) where
  cuff : ∀ i, ActualPantsCuffRim N i (label i)
  forest : ∀ i bit, ForestSlot N i bit (B.window i).levels

variable {label : Fin (C.boundaryCount k) ↪ ActualChamber B}

abbrev cuffSector (W : ActualRimFamily N label) (j : BoundaryIndex T.mesh) : ChamberSector orders :=
  ⟨label j.1, (W.cuff j.1).sector j.2⟩

abbrev cuffArc (W : ActualRimFamily N label) (j : BoundaryIndex T.mesh) (t : unitInterval) : N.Source :=
  radialSide N (cuffSector W j) ((W.cuff j.1).param j.2 t) 0

abbrev actualCuffSlot (W : ActualRimFamily N label) (j : BoundaryIndex T.mesh) :
    RetainedSlot T.mesh removed := (W.cuff j.1).slot j.2

abbrev actualSlotEquiv (D : DualTree T.mesh Finset.univ removed) (W : ActualRimFamily N label) :=
  retainedSlotEquiv D B (actualCuffSlot W) (fun j => (W.cuff j.1).slot_label j.2)

def indexedArc (W : ActualRimFamily N label) :
    RetainedSlotIndex T removed → unitInterval → N.Source :=
  Sum.elim (fun j => (W.forest j.1 j.2).arc) (cuffArc W)

/-- Read the normalized rim in the original retained-slot coordinates. -/
def retainedArc (D : DualTree T.mesh Finset.univ removed) (W : ActualRimFamily N label)
    (a : RetainedSlot T.mesh removed) : unitInterval → N.Source :=
  indexedArc W ((actualSlotEquiv D W).symm a)

theorem retainedArc_forest (D : DualTree T.mesh Finset.univ removed) (W : ActualRimFamily N label)
    (i : MeshBand T removed) (b : Bool) : retainedArc D W (actualForestSlot B i b) = (W.forest i b).arc := by
  change indexedArc W ((actualSlotEquiv D W).symm (actualSlotEquiv D W (Sum.inl (i, b)))) = _
  rw [Equiv.symm_apply_apply] <;> rfl

theorem retainedArc_cuff (D : DualTree T.mesh Finset.univ removed) (W : ActualRimFamily N label)
    (j : BoundaryIndex T.mesh) : retainedArc D W (actualCuffSlot W j) = cuffArc W j := by
  change indexedArc W ((actualSlotEquiv D W).symm (actualSlotEquiv D W (Sum.inr j))) = _
  rw [Equiv.symm_apply_apply] <;> rfl

theorem retainedArc_properties (D : DualTree T.mesh Finset.univ removed) (W : ActualRimFamily N label)
    (a : RetainedSlot T.mesh removed) :
    Continuous (retainedArc D W a) ∧ Injective (retainedArc D W a) ∧
      ∀ t, (N.disk (retainedArc D W a t)).val ∈ sphere (0 : Plane) 1 := by
  change Continuous (indexedArc W ((actualSlotEquiv D W).symm a)) ∧
    Injective (indexedArc W ((actualSlotEquiv D W).symm a)) ∧
    (∀ t, (N.disk (indexedArc W ((actualSlotEquiv D W).symm a) t)).val ∈ sphere (0 : Plane) 1)
  cases (actualSlotEquiv D W).symm a with
  | inl j =>
    exact ⟨(W.forest j.1 j.2).continuous, forestSlot_injective (W.forest j.1 j.2), (W.forest j.1 j.2).rim⟩
  | inr j =>
    exact ⟨((W.cuff j.1).embedded j.2).continuous, ((W.cuff j.1).embedded j.2).injective,
      (W.cuff j.1).on_rim j.2⟩

private theorem actual_cuff_separated (W : ActualRimFamily N label)
    (hc : ∀ i, capped (label i) = true) (i j : BoundaryIndex T.mesh)
    (hne : actualCuffSlot W i ≠ actualCuffSlot W j)
    {s t : unitInterval} (h₀ : s ≠ 0) (h₁ : s ≠ 1) : cuffArc W i s ≠ cuffArc W j t := by
  intro he
  have hk : cuffSector W i = cuffSector W j := radialSide_contact_sector N he
  let I := W.cuff i.1
  let l := cuffSector W i
  let u := I.param i.2
  let w := (W.cuff j.1).param j.2
  let θ := sectorTurn (orders l.1).marks l.2 ∘ S.angleChart l
  have hθ : Continuous θ := (sectorTurn_continuous (orders l.1).marks l.2).comp (S.angleChart l).continuous
  have hθi : Injective θ := (sectorTurn_affineChart_strictMono
    (orders l.1).marks l.2 (S.angleChart l) (S.angleChart_val l)).injective
  have hcomp : g l = cuffAngle I.left I.right I.lt ∘ θ := I.compression (I.sector i.2)
  obtain ⟨hcont, hinj⟩ := compressed_inner_parameter N l (hc i.1) u (I.embedded i.2)
  have hu := continuous_cuff_parameter I.left I.right I.lt i.2 θ u hθ hθi
    (I.angle_range i.2) (by rw [hcomp] at hcont; exact hcont)
  have hread (v : unitInterval) :
      ((orders l.1).chart (circlePoint (S.angleChart l (w v)).val)).val =
        roundSlot T.cells B.disk B.rim (actualCuffSlot W j) (edgeInterval.symm v) := by
    change ((orders (cuffSector W i).1).chart
      (circlePoint (S.angleChart (cuffSector W i) (w v)).val)).val = _
    rw [hk]
    exact (W.cuff j.1).outside j.2 v
  apply open_cuffSlots_separated N l (hc i.1) I.left I.right I.lt i.2 u w
    T.cells B.disk B.rim _ _ hne hcomp hu hinj (I.angle_range i.2) (I.outside i.2) hread (t := t) h₀ h₁
  change radialSide N (cuffSector W i) (u s) 0 = radialSide N (cuffSector W i) (w t) 0
  change radialSide N (cuffSector W i) (u s) 0 = radialSide N (cuffSector W j) (w t) 0 at he
  rwa [← hk] at he

theorem retainedArc_open_separated (D : DualTree T.mesh Finset.univ removed) (W : ActualRimFamily N label)
    (hc : ∀ i, capped (label i) = true) (a b : RetainedSlot T.mesh removed) (hne : a ≠ b)
    (s t : unitInterval) (h₀ : s ≠ 0) (h₁ : s ≠ 1) : retainedArc D W a s ≠ retainedArc D W b t := by
  let e := actualSlotEquiv D W
  have hi : e.symm a ≠ e.symm b := fun h => hne (e.symm.injective h)
  change indexedArc W (e.symm a) s ≠ indexedArc W (e.symm b) t
  generalize e.symm a = i at hi ⊢
  generalize e.symm b = j at hi ⊢
  rcases i with ⟨i, bit⟩ | i <;> rcases j with ⟨j, bit'⟩ | j
  · intro he
    obtain ⟨rfl, rfl⟩ := forestSlot_contact_of_open (W.forest i bit) (W.forest j bit') h₀ h₁ he
    exact hi rfl
  · intro he
    exact (forestSlot_inner_contact (W.forest i bit) (cuffSector W j)
      ((W.cuff j.1).param j.2 t) he).elim h₀ h₁
  · let u := (W.cuff i.1).param i.2
    obtain ⟨hcont, hinj⟩ := compressed_inner_parameter N (cuffSector W i) (hc i.1) u ((W.cuff i.1).embedded i.2)
    exact open_cuffSlot_ne_forestSlot (W.forest j bit') (cuffSector W i) (hc i.1) u hcont hinj h₀ h₁
  · exact actual_cuff_separated W hc i j (fun h => hi (e.injective (show e (Sum.inr i) = e (Sum.inr j) from h))) h₀ h₁

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsActualRimFamily
