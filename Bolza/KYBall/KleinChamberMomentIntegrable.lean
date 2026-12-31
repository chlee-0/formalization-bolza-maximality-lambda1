/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinColumnLoadBound
import Bolza.KYBall.KleinTrialChamberResidual

/-! Integrability of all three literal columns on the same Klein chamber. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KleinChamberMomentIntegrable

open MeasureTheory Set
open scoped BigOperators
open ThinPartFermi (Plane)
open KleinOctagonSquare (chi triangle)
open OctagonTrialColumns (column column_contDiffAt)
open KleinTrialLaplacian (laplacian)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinNativeVolume (areaDensity)

private def box : Set Plane := Icc ((0, 0) : Plane) (Real.sqrt chi, Real.sqrt chi)

private theorem chi_nonneg : 0 ≤ chi := by
  unfold chi
  exact sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by norm_num : (1 : ℝ)^2 ≤ 2))

private theorem chi_lt_half : chi < 1 / 2 := by
  unfold chi
  have h : Real.sqrt (2 : ℝ) < 3 / 2 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith

private theorem triangle_subset_box : triangle ⊆ box := by
  intro p hp
  rcases (show 0 < p.1 ∧ p.1 < Real.sqrt chi ∧ 0 < p.2 ∧ p.2 < chi * p.1 from hp)
    with ⟨hx, hx', hy, hy'⟩
  have hχ : chi ≤ 1 := by linarith [chi_lt_half]
  exact ⟨⟨hx.le, hy.le⟩, ⟨hx'.le, (hy'.trans_le (mul_le_of_le_one_left hx.le hχ)).le.trans hx'.le⟩⟩

private theorem box_subset_disk : box ⊆ {p | 0 < d p} := by
  intro p hp
  have hp' : (0 ≤ p.1 ∧ 0 ≤ p.2) ∧
      (p.1 ≤ Real.sqrt chi ∧ p.2 ≤ Real.sqrt chi) := hp
  have hx := (sq_le_sq₀ hp'.1.1 (Real.sqrt_nonneg chi)).mpr hp'.2.1
  have hy := (sq_le_sq₀ hp'.1.2 (Real.sqrt_nonneg chi)).mpr hp'.2.2
  rw [Real.sq_sqrt chi_nonneg] at hx hy
  change 0 < 1 - p.1 * p.1 - p.2 * p.2
  linarith only [hx, hy, chi_lt_half]

private theorem area_continuousOn : ContinuousOn areaDensity {p | 0 < d p} := by
  intro p hp
  have h : Continuous d := by unfold d; fun_prop
  have hd : 0 < d p := hp
  exact (continuousAt_const.div (h.continuousAt.mul (Real.continuous_sqrt.comp h).continuousAt)
    (mul_ne_zero hd.ne' (Real.sqrt_pos.mpr hd).ne')).continuousWithinAt

private theorem weighted_integrable {f : Plane → ℝ} (hf : ContinuousOn f {p | 0 < d p}) :
    IntegrableOn (fun p => areaDensity p * f p) triangle :=
  (((area_continuousOn.mul hf).mono box_subset_disk).integrableOn_compact
    (show IsCompact box from isCompact_Icc)).mono_set triangle_subset_box

theorem column_mass_integrable (j : Fin 3) :
    IntegrableOn (fun p => areaDensity p * column p j ^ 2) triangle := by
  have hc : ContinuousOn (fun p => column p j) {p | 0 < d p} :=
    fun _ hp => (column_contDiffAt hp j).continuousAt.continuousWithinAt
  exact weighted_integrable (hc.pow 2)

theorem column_residual_integrable (z : ℝ) (j : Fin 3) :
    IntegrableOn (fun p => areaDensity p * (laplacian (fun q => column q j) p - z * column p j) ^ 2)
      triangle := by
  have hc : ContinuousOn (fun p => column p j) {p | 0 < d p} :=
    fun _ hp => (column_contDiffAt hp j).continuousAt.continuousWithinAt
  exact weighted_integrable ((KleinColumnLoadBound.column_load_continuousOn j).sub
    (continuousOn_const.mul hc) |>.pow 2)

/-- The same compact positive-defect box bounds all three components. -/
theorem column_load_bounded (z : ℝ) :
    ∃ B : ℝ, ∀ j : Fin 3, ∀ p ∈ triangle,
      ‖laplacian (fun q => column q j) p - z * column p j‖ ≤ B := by
  have hc (j : Fin 3) : ContinuousOn (fun p => column p j) {p | 0 < d p} :=
    fun _ hp => (column_contDiffAt hp j).continuousAt.continuousWithinAt
  have hC (j : Fin 3) : ContinuousOn
      (fun p => laplacian (fun q => column q j) p - z * column p j) box :=
    ((KleinColumnLoadBound.column_load_continuousOn j).sub
      (continuousOn_const.mul (hc j))).mono box_subset_disk
  choose K hK using fun j => (show IsCompact box from isCompact_Icc).exists_bound_of_continuousOn (hC j)
  refine ⟨∑ j : Fin 3, max (K j) 0, fun j p hp => ?_⟩
  exact (hK j p (triangle_subset_box hp)).trans
    ((le_max_left (K j) 0).trans (Finset.single_le_sum
      (fun k _ => le_max_right (K k) 0) (Finset.mem_univ j)))


end Bolza.KYBall.KleinChamberMomentIntegrable

#print axioms Bolza.KYBall.KleinChamberMomentIntegrable.column_mass_integrable
#print axioms Bolza.KYBall.KleinChamberMomentIntegrable.column_residual_integrable
#print axioms Bolza.KYBall.KleinChamberMomentIntegrable.column_load_bounded
