/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankSourceMarks
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankTailCoordinates
public import Bolza.CutMeshPlanarNormalRimPasting
import Bolza.HyperbolicPants.DiskExtension

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankFullSlotChart

open Model Geodesics
open CutMeshDualTree CutMeshEqualityPantsDisk CutMeshEqualityPantsForest
open CutMeshEqualityPantsArcAttachment (Disk)
open CutMeshEqualityPantsEdgeInterval CutMeshEqualityPantsMarkedTransport
open CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalRim CutMeshPlanarNormalRimEndpoints
open CutMeshPlanarNormalRimPasting
open TorusTwoHoledCutMeshCore
open HighSystoleGeometryBetaFourBankChambers HighSystoleGeometryBetaFourBankSourceMarks
open HighSystoleGeometryBetaFourBankTailCoordinates

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val} {D : Pieces c₀ α} {k : Fin D.count}
variable {T : PieceMesh D k} {removed : Finset (Fin T.e)}

private def slotReparam (B : FourBankChambers T removed) (s : RetainedSlot T.mesh removed) :
    unitInterval ≃ₜ unitInterval := by
  classical
  exact if h : ∃ p, bankSlot B p = s then (bankLevel B (Classical.choose h)).symm
    else Homeomorph.refl _

private theorem slotReparam_bank (B : FourBankChambers T removed) (p : WindowSide T removed) :
    slotReparam B (bankSlot B p) = (bankLevel B p).symm := by
  let h : ∃ q, bankSlot B q = bankSlot B p := ⟨p, rfl⟩
  have he := bankSlot_injective B (Classical.choose_spec h)
  rw [slotReparam, dif_pos h, he]

private theorem slotReparam_endpoints (B : FourBankChambers T removed)
    (s : RetainedSlot T.mesh removed) : slotReparam B s 0 = 0 ∧ slotReparam B s 1 = 1 := by
  classical
  by_cases h : ∃ p, bankSlot B p = s
  · obtain ⟨p, rfl⟩ := h
    rw [slotReparam_bank]
    exact ⟨(bankLevel B p).injective
      (((bankLevel B p).apply_symm_apply 0).trans (bankLevel_zero B p).symm),
      (bankLevel B p).injective
      (((bankLevel B p).apply_symm_apply 1).trans (bankLevel_one B p).symm)⟩
  · rw [slotReparam, dif_neg h]
    exact ⟨rfl, rfl⟩

/-- Identify the entire marked source rim with the rim used by the target
patches. Each forest slot reads the inverse of its chosen normalization
at every parameter, including the two closed tails. Cuff traces stay fixed. -/
theorem exists_four_bank_full_slot_chart {Z : Type} [TopologicalSpace Z]
    (M : MarkedSourceDisk T removed Z) (B : FourBankChambers T removed)
    (tree : DualTree T.mesh Finset.univ removed) :
    ∃ H : Z ≃ₜ Disk,
      (∀ (p : WindowSide T removed) (u : unitInterval),
        H (M.slot (bankSlot B p) (edgeInterval.symm u)) =
          rimPoint (rimSlot T.cells B.disk B.rim (bankSlot B p)
            (edgeInterval.symm ((bankLevel B p).symm u)))) ∧
      (∀ (s : RetainedSlot T.mesh removed), slotLabel s ∈ T.mesh.boundaryEdges →
        ∀ u : unitInterval, H (M.slot s (edgeInterval.symm u)) =
          rimPoint (rimSlot T.cells B.disk B.rim s (edgeInterval.symm u))) := by
  obtain ⟨G, hG⟩ := exists_rim_homeomorph_of_slot_reparametrizations T.cells tree B.disk B.rim
    (slotReparam B) (fun s => (slotReparam_endpoints B s).1)
    (fun s => (slotReparam_endpoints B s).2)
  let E := HyperbolicPants.DiskExtension.extend G
  let H := M.compare.symm.trans (B.disk.trans E)
  have hread (s : RetainedSlot T.mesh removed) (u : unitInterval) :
      H (M.slot s (edgeInterval.symm u)) =
        rimPoint (rimSlot T.cells B.disk B.rim s (edgeInterval.symm (slotReparam B s u))) := by
    have hsrc : M.compare.symm (M.slot s (edgeInterval.symm u)) =
        cutSide T.cells removed s.val (edgeInterval.symm u) := by
      rw [M.slot_trace, M.compare.symm_apply_apply]
    let z := rimSlot T.cells B.disk B.rim s (edgeInterval.symm u)
    change E (B.disk (M.compare.symm (M.slot s (edgeInterval.symm u)))) = _
    rw [hsrc]
    change E (rimPoint z) = _
    have he : E (rimPoint z) = rimPoint (G z) :=
      Subtype.ext (HyperbolicPants.DiskExtension.extend_boundary G z)
    rw [he, hG s u]
  refine ⟨H, ?_, ?_⟩
  · intro p u
    rw [hread, slotReparam_bank]
  · intro s hs u
    have hn : ¬ ∃ p, bankSlot B p = s := by
      rintro ⟨p, rfl⟩
      rw [bankSlot_label] at hs
      exact (mem_forestEdges.mp p.1.property).2 hs
    rw [hread, slotReparam, dif_neg hn] <;> rfl

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankFullSlotChart
