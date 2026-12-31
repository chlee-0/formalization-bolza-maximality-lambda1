/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBandSourceDisk

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusBandRimRetraction

open Set Metric
open PaperSkeleton.BersDraft.HyperellipticQuotientSphereTwoCells (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (leftPoint rightPoint)
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalBandDepth
open CutMeshPlanarNormalBandPatchMap CutMeshPlanarNormalBandSourceDisk
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalLevelWindow

variable {ι : Type} {p q : ι → ℂ} {r : ι → ℝ}
variable (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))

/-- Retract the half-bands to their original rim sides, keeping the
level and half label. The original disk is fixed pointwise. -/
def bandRetraction : BandAttachment F → Disk :=
  Quot.lift (Sum.elim id (fun w : BandPatches r => outerBandPoint F w.1 w.2.1 w.2.2.1)) (by
    rintro _ _ ⟨s, rfl, rfl⟩
    rfl)

theorem bandRetraction_left (w : Disk) : bandRetraction F (leftPoint _ _ w) = w := rfl

theorem bandRetraction_right (i : ι) (bit : Bool) (t : LevelInterval (r i))
    (u : unitInterval) :
    bandRetraction F (rightPoint _ _ ⟨i, bit, t, u⟩) = outerBandPoint F i bit t := rfl

theorem bandRetraction_continuous : Continuous (bandRetraction F) := by
  unfold bandRetraction
  apply continuous_quot_lift
  refine continuous_id.sumElim (continuous_sigma_iff.mpr fun i => ?_)
  refine continuous_prod_of_discrete_left.mpr fun bit => ?_
  exact (halfBandDisk_continuous (F i) bit).comp (continuous_fst.prodMk continuous_const)

theorem outerBandPoint_on_rim
    (hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1)
    (i : ι) (bit : Bool) (t : LevelInterval (r i)) :
    (outerBandPoint F i bit t).val ∈ sphere (0 : ℂ) 1 := by
  change (F i (t, bandDepth bit 0)).val ∈ sphere (0 : ℂ) 1
  rw [bandDepth_zero]
  cases bit
  · exact (hR i t 0).mpr (Or.inl rfl)
  · exact (hR i t 1).mpr (Or.inr rfl)

end Bolza.G4AnnulusBandRimRetraction
