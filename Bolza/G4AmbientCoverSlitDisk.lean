/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesSlitCuffChart
public import Bolza.G4TorusSidesDiskScale
public import Bolza.G4TorusSidesRealDiameter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientCoverSlitDisk

open Set Metric Topology PaperSkeleton.Model
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder (Radial center)
open G4TorusSidesSlitCuffChart
open G4TorusSidesCollarSide (collarCore)
open G4TorusSidesCrosscutRim
open G4TorusSidesDiskScale (diskScale diskScale_mem_open)
open G4TorusSidesRealDiameter (realDiameter im_eq_zero_iff_mem_realDiameter)

private theorem scale_re (a r : ℝ) (hr : 0 < r) (z : ℂ) :
    (diskScale ((a + 1 / 2 : ℝ) : ℂ) hr z).re = r * z.re + (a + 1 / 2) := by
  change (((r : ℂ) * z) + ((a + 1 / 2 : ℝ) : ℂ)).re = _
  simp [Complex.add_re, Complex.mul_re]

private theorem scale_im (a r : ℝ) (hr : 0 < r) (z : ℂ) :
    (diskScale ((a + 1 / 2 : ℝ) : ℂ) hr z).im = r * z.im := by
  change (((r : ℂ) * z) + ((a + 1 / 2 : ℝ) : ℂ)).im = _
  simp [Complex.add_im, Complex.mul_im]

private theorem disk_fits (a r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) :
    Disk ⊆ diskScale ((a + 1 / 2 : ℝ) : ℂ) hr ⁻¹' slitDomain a := by
  intro z hz
  have hnorm := mem_closedBall_zero_iff.mp hz
  have hre := abs_le.mp ((Complex.abs_re_le_norm z).trans hnorm)
  have him := abs_le.mp ((Complex.abs_im_le_norm z).trans hnorm)
  change (diskScale ((a + 1 / 2 : ℝ) : ℂ) hr z).re ∈ Ioo a (a + 1) ∧
    (diskScale ((a + 1 / 2 : ℝ) : ℂ) hr z).im ∈ Ioo (-2 : ℝ) 2
  rw [scale_re, scale_im]
  exact ⟨⟨by nlinarith [mul_le_mul_of_nonneg_left hre.1 hr.le],
      by nlinarith [mul_le_mul_of_nonneg_left hre.2 hr.le]⟩,
    ⟨by nlinarith [mul_le_mul_of_nonneg_left him.1 hr.le],
      by nlinarith [mul_le_mul_of_nonneg_left him.2 hr.le]⟩⟩

/-- Normalize the round disk in the slit moving bicollar. The moving
trace is exactly its diameter, and all contacts lie in its open disk. -/
theorem exists_disk_in_clear_slit {X : Surface}
    (G : Radial × UnitAddCircle → X.carrier) (hG : IsOpenEmbedding G)
    {K : Set X.carrier} (a r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2)
    (hclear : ∀ t ∈ Icc a (a + 1), G (center, (t : UnitAddCircle)) ∈ K →
      |t - (a + 1 / 2)| < r) :
    ∃ (O : Set ℂ) (F : O → X.carrier), IsOpen O ∧ IsOpenEmbedding F ∧ Disk ⊆ O ∧
      collarCore G ∩ (F '' ((Subtype.val : O → ℂ) ⁻¹' Disk)) =
        F '' ((Subtype.val : O → ℂ) ⁻¹' range realDiameter) ∧
      collarCore G ∩ K ⊆ F '' ((Subtype.val : O → ℂ) ⁻¹' ball (0 : ℂ) 1) := by
  let c : ℂ := ((a + 1 / 2 : ℝ) : ℂ)
  let S := diskScale c hr
  let O := S ⁻¹' slitDomain a
  let J : O ≃ₜ slitDomain a := S.subtype (fun _ => Iff.rfl)
  let F := slitChart G a ∘ J
  let hF := (slitChart_openEmbedding hG a).comp J.isOpenEmbedding
  have hD : Disk ⊆ O := disk_fits a r hr hr'
  refine ⟨O, F, (slitDomain_open a).preimage S.continuous, hF, hD, ?_, ?_⟩
  · have hread (z : O) (hz : z.val ∈ Disk) :
        F z ∈ collarCore G ↔ z.val ∈ range realDiameter := by
      change slitChart G a (J z) ∈ collarCore G ↔ _
      rw [slitChart_mem_core_iff hG]
      change (S z.val).im = 0 ↔ _
      change (diskScale c hr z.val).im = 0 ↔ _
      rw [scale_im a r hr, mul_eq_zero, or_iff_right hr.ne']
      exact im_eq_zero_iff_mem_realDiameter ⟨z.val, hz⟩
    refine Subset.antisymm ?_ ?_
    · rintro y ⟨hy, z, hz, rfl⟩
      exact ⟨z, (hread z hz).mp hy, rfl⟩
    · rintro y ⟨z, hz, rfl⟩
      have hzD := cut_subset_disk G4TorusSidesRealDiameter.realDiameter_crosscut hz
      exact ⟨(hread z hzD).mpr hz, z, hzD, rfl⟩
  · rintro y ⟨⟨θ, rfl⟩, hy⟩
    letI periodPositive : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    let t := AddCircle.equivIco (1 : ℝ) a θ
    have ht : (t.val : UnitAddCircle) = θ := AddCircle.coe_equivIco
    have hdist := hclear t.val ⟨t.property.1, t.property.2.le⟩ (by rwa [ht])
    have htB : (t.val : ℂ) ∈ ball c r := by
      rw [mem_ball, show c = ((a + 1 / 2 : ℝ) : ℂ) from rfl,
        dist_eq_norm]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hdist
    let z := S.symm (t.val : ℂ)
    have hzB : z ∈ ball (0 : ℂ) 1 := (diskScale_mem_open hr).mp (by
      change S (S.symm (t.val : ℂ)) ∈ ball c r
      rwa [S.apply_symm_apply])
    let w : O := ⟨z, hD (ball_subset_closedBall hzB)⟩
    refine ⟨w, hzB, ?_⟩
    have hJ : (J w).val = (t.val : ℂ) := S.apply_symm_apply _
    unfold F
    change slitChart G a (J w) = G (center, θ)
    unfold slitChart
    apply congrArg G
    apply Prod.ext
    · apply Subtype.ext
      change (J w).val.im = 0
      rw [hJ, Complex.ofReal_im]
    · change ((J w).val.re : UnitAddCircle) = θ
      rw [hJ, Complex.ofReal_re]
      exact ht

end Bolza.G4AmbientCoverSlitDisk
