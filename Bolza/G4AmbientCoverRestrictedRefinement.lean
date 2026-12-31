/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientCoverRestrictedPosition
import Bolza.G4TorusSidesRepresentativeBicollar
import Bolza.G4AmbientCoverClearPoint
import Bolza.G4AmbientCoverClearSlit
import Bolza.G4AmbientCoverSlitDisk
import Bolza.G4AmbientCoverSingleDiskPosition
import Bolza.G4TorusSidesRealDiameter
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientCoverRestrictedRefinement

open Set Metric Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open G4AmbientCoverRestrictedPosition (RestrictedAmbientCoverBandRefinement)
open G4AmbientCoverClearPoint (exists_moving_point_off_fixed)
open G4AmbientCoverClearSlit (exists_clear_slit_radius)
open G4AmbientCoverSlitDisk (exists_disk_in_clear_slit)
open G4AmbientCoverSingleDiskPosition (exists_finite_position_of_single_disk)
open G4TorusSidesRepresentativeBicollar (exists_representative_bicollar)
open G4TorusSidesCollarSide (collarCore)
open G4TorusSidesCrosscutRim (Disk cut_subset_disk)
open G4TorusSidesRealDiameter (realDiameter realDiameter_crosscut)

private theorem diameter_end_avoids {X : Surface} {P K : Set X.carrier}
    {O : Set ℂ} (F : O → X.carrier) (hF : Function.Injective F) (hD : Disk ⊆ O)
    (htrace : P ∩ (F '' ((Subtype.val : O → ℂ) ⁻¹' Disk)) =
      F '' ((Subtype.val : O → ℂ) ⁻¹' range realDiameter))
    (hcontacts : P ∩ K ⊆ F '' ((Subtype.val : O → ℂ) ⁻¹' ball (0 : ℂ) 1))
    (j : unitInterval) (hj : realDiameter j ∉ ball (0 : ℂ) 1) :
    F ⟨realDiameter j, hD (cut_subset_disk realDiameter_crosscut (mem_range_self j))⟩ ∉ K := by
  let z : O := ⟨realDiameter j, hD (cut_subset_disk realDiameter_crosscut (mem_range_self j))⟩
  have hz : F z ∈ P := (htrace.symm.subset ⟨z, mem_range_self j, rfl⟩).1
  intro h
  obtain ⟨w, hw, he⟩ := hcontacts ⟨hz, h⟩
  have he' := congrArg (Subtype.val : O → ℂ) (hF he)
  change w.val ∈ ball (0 : ℂ) 1 at hw
  rw [he'] at hw
  exact hj hw

/-- The bicollar of the moving representative can be slit off the
cuff. Replacing the enclosed crosscut puts it into finite position. -/
theorem restricted_ambient_cover_band_refinement (X : Surface) :
    RestrictedAmbientCoverBandRefinement X := by
  intro x p ξ hp hh hne
  obtain ⟨z, hz, hzk⟩ := exists_moving_point_off_fixed p ξ.path hp ξ.simple hne
  obtain ⟨G, hG, hcore⟩ := exists_representative_bicollar ξ p hp hh
  have hoff : ∃ θ, G (PaperSkeleton.BersDraft.CutTopologyCuffCylinder.center, θ) ∉ range ξ.path := by
    obtain ⟨θ, hθ⟩ := hcore.symm.subset hz
    change G (PaperSkeleton.BersDraft.CutTopologyCuffCylinder.center, θ) = z at hθ
    exact ⟨θ, by rwa [hθ]⟩
  obtain ⟨a, r, hr, hr', hclear⟩ := exists_clear_slit_radius G hG.continuous
    (isCompact_range ξ.path.continuous).isClosed hoff
  obtain ⟨O, F, hO, hF, hD, htrace, hcontacts⟩ := exists_disk_in_clear_slit G hG a r hr hr' hclear
  rw [hcore] at htrace hcontacts
  apply exists_finite_position_of_single_disk p ξ hO F hF hD realDiameter realDiameter_crosscut htrace
  · exact hcontacts.trans (image_mono (preimage_mono ball_subset_closedBall))
  · apply diameter_end_avoids F hF.injective hD htrace hcontacts 0
    rw [realDiameter.source, mem_ball_zero_iff]
    norm_num [norm_neg]
  · apply diameter_end_avoids F hF.injective hD htrace hcontacts 1
    rw [realDiameter.target, mem_ball_zero_iff]
    norm_num

end Bolza.G4AmbientCoverRestrictedRefinement
