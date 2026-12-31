/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBandInSlots
public import Bolza.CutMeshPlanarNormalPairedHalves
public import Bolza.CutMeshPlanarNormalRimSlotCoordinates
import Bolza.CutMeshPlanarNormalParameterOrientation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalAlignedBandSlots

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedTransport
open PaperSkeleton.BersDraft.CutMeshEqualityPantsRoundRim
open CutMeshPlanarNormalRim CutMeshPlanarNormalRimEndpoints CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalMarkedCircle CutMeshPlanarNormalCircleChords CutMeshPlanarNormalChordLine
open CutMeshPlanarNormalForestWindows CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalBandInSlots
open CutMeshPlanarNormalPairedHalves CutMeshPlanarNormalRimSlotCoordinates CutMeshPlanarNormalParameterOrientation

local notation "edgeMidpoint" => CutMeshPlanarNormalBridgeParameters.midpoint

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

/-- The original parameters of the circular band sides have a common
orientation. Their level-zero points are the two occurrences of the
original midpoint, so both parameters can use the same level window. -/
theorem exists_aligned_band_slot_parameters (R : CellRealization K M)
    (D : DualTree M Finset.univ removed) (hχ : (v : ℤ) - (e : ℤ) + (f : ℤ) + (b : ℤ) = 2)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p q : RetainedSlot M removed) (hpq : p ≠ q) (he : slotLabel p = slotLabel q)
    (ha : slotLabel p ∈ forestEdges M removed) {r : ℝ} (hr : 0 < r)
    (hsecant : ∀ t ∈ Icc (-r) r, ∃ z ∈ ball (0 : ℂ) 1,
      chordSide (roundPoint (circleMidpoint R E hE p)) (roundPoint (circleMidpoint R E hE q)) z = t) :
    let P := roundPoint (circleMidpoint R E hE p)
    let Q := roundPoint (circleMidpoint R E hE q)
    ∃ δ : ℝ, ∃ hδ : 0 < δ, δ ≤ r ∧
      let I := ↥(Icc (-δ) δ)
      let t₀ : I := ⟨0, neg_nonpos.mpr hδ.le, hδ.le⟩
      ∃ u v : I → unitInterval, Continuous u ∧ Continuous v ∧
        ((StrictMono u ∧ StrictMono v) ∨ (StrictAnti u ∧ StrictAnti v)) ∧
        u t₀ = edgeInterval edgeMidpoint ∧ v t₀ = edgeInterval edgeMidpoint ∧
        (∀ t, u t ≠ 0 ∧ u t ≠ 1 ∧ v t ≠ 0 ∧ v t ≠ 1) ∧
        let a := roundSlot R E hE p ∘ edgeInterval.symm ∘ u
        let b := roundSlot R E hE q ∘ edgeInterval.symm ∘ v
        range a ∪ range b = closedBand P Q δ ∩ sphere 0 1 ∧
        ∀ t, chordSide P Q (a t) = t.val ∧ chordSide P Q (b t) = t.val := by
  let P := roundPoint (circleMidpoint R E hE p)
  let Q := roundPoint (circleMidpoint R E hE q)
  obtain ⟨δ, hδ, hδr, A, B, hA, hB, hAs, hBs, hA₀, hB₀, htrace, hlevels⟩ :=
    exists_band_sides_in_actual_slots R D E hE p q hpq hr hsecant
  let I := ↥(Icc (-δ) δ)
  let t₀ : I := ⟨0, neg_nonpos.mpr hδ.le, hδ.le⟩
  obtain ⟨u, huC, huI, huInside, huSlot⟩ :=
    exists_open_slot_parameters R D E hE p A hA.continuous hA.injective hAs
  obtain ⟨w, hwC, hwI, hwInside, hwSlot⟩ :=
    exists_open_slot_parameters R D E hE q B hB.continuous hB.injective hBs
  have hu₀ : u t₀ = edgeInterval edgeMidpoint := by
    apply edgeInterval.symm.injective
    rw [edgeInterval.symm_apply_apply]
    exact rimSlot_injective R D E hE p ((huSlot t₀).trans hA₀)
  have hw₀ : w t₀ = edgeInterval edgeMidpoint := by
    apply edgeInterval.symm.injective
    rw [edgeInterval.symm_apply_apply]
    exact rimSlot_injective R D E hE q ((hwSlot t₀).trans hB₀)
  have huArc (t : I) : roundSlot R E hE p (edgeInterval.symm (u t)) =
      roundPoint (rimCircle (A t)) := congrArg (roundPoint ∘ rimCircle) (huSlot t)
  have hwArc (t : I) : roundSlot R E hE q (edgeInterval.symm (w t)) =
      roundPoint (rimCircle (B t)) := congrArg (roundPoint ∘ rimCircle) (hwSlot t)
  have hlevelU (t : I) : chordSide P Q (roundSlot R E hE p (edgeInterval.symm (u t))) = t.val := by
    rw [huArc]
    exact (hlevels t).1
  have hlevelW (t : I) : chordSide P Q (roundSlot R E hE q (edgeInterval.symm (w t))) = t.val := by
    rw [hwArc]
    exact (hlevels t).2
  have hhalf (t : I) : (u t).val ≤ 1 / 2 ↔ (w t).val ≤ 1 / 2 := by
    by_cases ht : t = t₀
    · rw [ht, hu₀, hw₀]
    · have hn (f : I → unitInterval) (hf : Function.Injective f) (hf₀ : f t₀ = edgeInterval edgeMidpoint) :
          edgeInterval.symm (f t) ≠ edgeMidpoint := by
        intro h
        have h' := congrArg edgeInterval h
        rw [edgeInterval.apply_symm_apply] at h'
        exact ht (hf (h'.trans hf₀.symm))
      have hI := paired_slot_secant_sign_iff R D hχ E hE p q hpq he ha (hn u huI hu₀) (hn w hwI hw₀)
      have htSign :
          (0 ≤ chordSide P Q (roundSlot R E hE p (edgeInterval.symm (u t)))) ↔
          (0 ≤ chordSide P Q (roundSlot R E hE q (edgeInterval.symm (w t)))) := by
        rw [hlevelU, hlevelW]
      simpa only [edgeInterval.apply_symm_apply] using hI.mp htSign
  have huc : (u t₀).val = 1 / 2 := by
    rw [hu₀, CutMeshPlanarNormalBridgeParameters.midpoint_coordinate]
  have hwc : (w t₀).val = 1 / 2 := by
    rw [hw₀, CutMeshPlanarNormalBridgeParameters.midpoint_coordinate]
  have horient : (StrictMono u ∧ StrictMono w) ∨ (StrictAnti u ∧ StrictAnti w) :=
    same_orientation_of_half_test hδ (fun t => (u t).val) (fun t => (w t).val)
      (continuous_subtypeVal.comp huC) (continuous_subtypeVal.comp hwC)
      (fun _ _ h => huI (Subtype.ext h)) (fun _ _ h => hwI (Subtype.ext h)) (1 / 2) huc hwc hhalf
  refine ⟨δ, hδ, hδr, u, w, huC, hwC, horient, hu₀, hw₀,
    fun t => ⟨(huInside t).1, (huInside t).2, (hwInside t).1, (hwInside t).2⟩, ?_, ?_⟩
  · rw [show roundSlot R E hE p ∘ edgeInterval.symm ∘ u = roundPoint ∘ rimCircle ∘ A from funext huArc,
        show roundSlot R E hE q ∘ edgeInterval.symm ∘ w = roundPoint ∘ rimCircle ∘ B from funext hwArc]
    exact htrace
  · exact fun t => ⟨hlevelU t, hlevelW t⟩

end Bolza.CutMeshPlanarNormalAlignedBandSlots
