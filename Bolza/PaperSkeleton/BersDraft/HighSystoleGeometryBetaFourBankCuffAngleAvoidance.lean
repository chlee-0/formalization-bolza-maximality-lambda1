/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankOriginalCuffRim
public import Bolza.G4AnnulusSectorRimUnique
import all Bolza.CutMeshPlanarNormalActualChamberRim
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankCuffAngleAvoidance

open Set Metric Model Geodesics
open CutMeshEqualityPantsEdgeInterval CutMeshEqualityPantsTreeMarks CutMeshEqualityPantsForest
open CutMeshEqualityPantsCircleInterval TorusTwoHoledCutMeshCore
open TorusTwoHoledCutPieces (boundaryCount)
open CutMeshPlanarNormalActualChamberRim CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalChamberSourceDisk CutMeshPlanarNormalForestWindows
open CutMeshPlanarNormalNormalizedChamberDisk
open G4AnnulusBandRimRetraction G4AnnulusNormalizedRadialSide G4AnnulusSectorRimProjection
open G4AnnulusSectorRimUnique G4AnnulusSectorTurn
open HighSystoleGeometryBetaFourBankActualDisk HighSystoleGeometryBetaFourBankChambers
open HighSystoleGeometryBetaFourBankOriginalCuffRim
open HighSystoleGeometryBetaFourBankTailCoordinates (bandScore)

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val} {D : Pieces c₀ α} {k : Fin D.count}
variable {T : PieceMesh D k} {removed : Finset (Fin T.e)}
variable {B : FourBankChambers T removed} {F : FourBankRectangles B}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : FourBankChamberOrders B F} {capped : FourBankChamberIndex B → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}
variable {N : NormalizedChamberDisk A g hm}

private theorem parameter_open_of_open_range (f : unitInterval → unitInterval)
    (hc : Continuous f) (hi : Function.Injective f) {a d u : unitInterval}
    (hr : range f = Icc a d) (hu : f u ∈ Ioo a d) : u ≠ 0 ∧ u ≠ 1 := by
  have hL : a ∈ range f := by rw [hr]; exact left_mem_Icc.mpr (hu.1.trans hu.2).le
  have hR : d ∈ range f := by rw [hr]; exact right_mem_Icc.mpr (hu.1.trans hu.2).le
  obtain ⟨x, hx⟩ := hL
  obtain ⟨y, hy⟩ := hR
  rcases hc.strictMono_of_inj_boundedOrder' hi with h | h
  · refine ⟨fun e => hu.1.not_ge ?_, fun e => hu.2.not_ge ?_⟩
    · rw [e, ← hx]
      exact h.monotone x.property.1
    · rw [e, ← hy]
      exact h.monotone y.property.2
  · refine ⟨fun e => hu.2.not_ge ?_, fun e => hu.1.not_ge ?_⟩
    · rw [e, ← hy]
      exact h.antitone y.property.1
    · rw [e, ← hx]
      exact h.antitone x.property.2

/-- A sector parameter whose retraction lies on an original forest slot
cannot lie inside a cuff interval. The two sector charts may differ. -/
theorem four_bank_forest_trace_avoids_open_cuff {i : Fin (boundaryCount D.incident k)}
    (mark : FourBankCuffRim N i) (hc : ∀ l, Continuous (mark.param l))
    (j : Fin ((orders (fourBankChamberLabel B i)).marks.length + 1)) (t : unitInterval)
    (s : RetainedSlot T.mesh removed) (hs : slotLabel s ∈ forestEdges T.mesh removed)
    (v : unitInterval)
    (he : (bandRetraction F (A.attach.baseArc ⟨fourBankChamberLabel B i, j⟩ t)).val =
      roundSlot T.cells B.disk B.rim s (edgeInterval.symm v))
    (l : Fin ((T.mesh.cycle i).length + 1)) :
    sectorTurn (orders (fourBankChamberLabel B i)).marks j (A.angleChart ⟨fourBankChamberLabel B i, j⟩ t)
      ∉ Ioo (mark.left l) (mark.right l) := by
  intro h
  let c := fourBankChamberLabel B i
  let C := (orders c).marks
  let E := A.angleChart ⟨c, mark.sector l⟩
  let θ := sectorTurn C (mark.sector l) ∘ E ∘ mark.param l
  let w := sectorTurn C j (A.angleChart ⟨c, j⟩ t)
  have hr : range θ = Icc (mark.left l) (mark.right l) := mark.angle_range l
  have hw : w ∈ Ioo (mark.left l) (mark.right l) := h
  have hmem : w ∈ range θ := by
    rw [hr]
    exact ⟨hw.1.le, hw.2.le⟩
  obtain ⟨u, hu⟩ := hmem
  have hci : Function.Injective (mark.param l) := fun x y e =>
    (mark.closed_arc l).injective
      (congrArg (fun a => radialSide N ⟨c, mark.sector l⟩ a 0) e)
  have hθ : Continuous θ :=
    (sectorTurn_continuous C (mark.sector l)).comp (E.continuous.comp (hc l))
  have hθi : Function.Injective θ :=
    (sectorTurn_strictMono C (mark.sector l)).injective.comp (E.injective.comp hci)
  have hopen : u ≠ 0 ∧ u ≠ 1 :=
    parameter_open_of_open_range θ hθ hθi hr (hu.symm ▸ hw)
  have hcircle : circlePoint (A.angleChart ⟨c, j⟩ t).val = circlePoint (E (mark.param l u)).val := by
    calc
      _ = circlePoint (C.start + w.val) :=
        (circlePoint_sectorTurn C j (A.angleChart ⟨c, j⟩ t)).symm
      _ = circlePoint (C.start + (θ u).val) :=
        congrArg (fun a : unitInterval => circlePoint (C.start + a.val)) hu.symm
      _ = _ := circlePoint_sectorTurn C (mark.sector l) (E (mark.param l u))
  have hfront : sectorFrontPoint A ⟨c, j⟩ t =
      roundSlot T.cells B.disk B.rim (mark.slot l) (edgeInterval.symm u) := by
    unfold sectorFrontPoint
    rw [hcircle]
    exact mark.outer_trace l u
  have hret := sector_retraction_at_round_point A ⟨c, j⟩ t
    (roundSlot_mem_sphere T.cells B.disk B.rim (mark.slot l) _) hfront
  have hcut := roundSlot_eq_cutSide T.cells B.disk B.rim (mark.slot l) s _ _ (hret.symm.trans he)
  have hslot : mark.slot l = s :=
    Subtype.ext (cutSide_open_disjoint T.cells (mark.slot l).property hopen.1 hopen.2 _ hcut)
  have hboundary : slotLabel (mark.slot l) ∈ T.mesh.boundaryEdges :=
    (T.mesh.boundaryCover _).mpr ⟨i, l, (mark.slot_label l).symm⟩
  exact (mem_forestEdges.mp hs).2 ((congrArg slotLabel hslot) ▸ hboundary)

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankCuffAngleAvoidance
