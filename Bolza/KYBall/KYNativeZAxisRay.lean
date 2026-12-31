/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZInverseOdd
import Bolza.KYBall.OctagonMarkedAxisReadout

/-! The midpoint marking selects an actual positive real ray for the
inverse of the native zero chart. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZAxisRay

open Set Filter Topology GluedCurve
open scoped UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry systole systole_pos)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open NativeMarkedDiskCoframe (diskMap)
open NativeMarkedInverseCenter (diskMap_center)
open NativeMarkedInverseContinuation (diskMap_complex)
open OctagonMarkedInterior (point)
open ThinPartCayleySchwarz (toDisk fromDisk_toDisk)
open PaperSkeleton.BolzaFN.C7Theta.AxisGeometry (axisLine axis_isometry axis_zero axis_eq_vertical)
open OctagonMarkedAxisReadout (exists_axis_readout)

local notation "zeroChart" => CurveAtlas.chart false CurveAtlas.Kind.zero
local notation "rot" => R2EOctagonBelyiSide.Action.rotation

private def axisRadius (t : ℝ) : ℝ := (Real.exp t - 1) / (Real.exp t + 1)

private theorem disk_axis_eq (t : ℝ) :
    toDisk UpperHalfPlane.I (axisLine t) = (axisRadius t : ℂ) := by
  rw [axis_eq_vertical]
  unfold toDisk axisRadius R2EOctagonBelyiSide.Points.vertical
  rw [UpperHalfPlane.coe_I, Complex.conj_I]
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one]
  change ((Real.exp t : ℂ) * Complex.I - Complex.I) /
    ((Real.exp t : ℂ) * Complex.I - -Complex.I) = ((Real.exp t : ℂ) - 1) / ((Real.exp t : ℂ) + 1)
  rw [show (Real.exp t : ℂ) * Complex.I - Complex.I =
      ((Real.exp t : ℂ) - 1) * Complex.I by ring,
    show (Real.exp t : ℂ) * Complex.I - -Complex.I =
      ((Real.exp t : ℂ) + 1) * Complex.I by ring]
  exact mul_div_mul_right _ _ Complex.I_ne_zero

set_option maxHeartbeats 1000000 in
/-- The squared inverse has positive real values along the positive real
ramified parameter, for either of the two marked lifts. -/
theorem positive_ray (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (hc : CenterMark F) (hm : MidpointMark F) (he : e = 1 ∨ e = rot ^ 4)
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hd : deriv f 0 ≠ 0)
    (hInv : (fun ζ => f (zeroChart (diskMap G F e ζ))) =ᶠ[𝓝 (0 : ℂ)] id) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∃ x : ℝ, 0 < x ∧ f (t : ℂ) ^ 2 = (x : ℂ) := by
  obtain ⟨r, hrCont, hrMono, hrZero, _, hrBranch⟩ := exists_axis_readout G F hm
  have hTarget : (0 : ℂ) ∈ (zeroChart).target := by
    rw [CurveAtlas.chart_target]
    exact BranchChart.zero_in_domain
  have hSrc : diskMap G F e 0 ∈ (zeroChart).source := by
    rw [diskMap_center G F e hc he]
    exact (zeroChart).map_target hTarget
  let ζ (s : ℝ) := toDisk UpperHalfPlane.I (axisLine s)
  have hζ0 : ζ 0 = 0 := by rw [show ζ 0 = toDisk UpperHalfPlane.I (axisLine 0) from rfl, disk_axis_eq]; simp [axisRadius]
  have hζNear : Tendsto ζ (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    have hCont : Continuous ζ :=
      (ThinPartCayleySchwarz.toDisk_analytic UpperHalfPlane.I).continuous.comp axis_isometry.continuous
    have ht : Tendsto ζ (𝓝 (0 : ℝ)) (𝓝 (ζ 0)) := hCont.continuousAt.tendsto
    rwa [hζ0] at ht
  have hRead := (diskMap_complex G F e (show ‖(0 : ℂ)‖ < 1 by norm_num) he).continuousAt
  have hGood : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ),
      diskMap G F e (ζ s) ∈ (zeroChart).source ∧ f (zeroChart (diskMap G F e (ζ s))) = ζ s :=
    hζNear.eventually ((hRead.eventually ((zeroChart).open_source.mem_nhds hSrc)).and hInv)
  obtain ⟨δ, hδ, hGoodBall⟩ := Metric.mem_nhds_iff.mp hGood
  let ε := min (δ / 2) (systole / 2)
  have hε : 0 < ε := lt_min (half_pos hδ) (half_pos systole_pos)
  have hb : Icc (0 : ℝ) ε ⊆ Icc 0 (systole / 2) := Icc_subset_Icc le_rfl (min_le_right _ _)
  have hrε : 0 < r ε := by
    simpa only [hrZero] using
      hrMono (hb ⟨le_rfl, hε.le⟩) (hb ⟨hε.le, le_rfl⟩) hε
  have hOdd : (fun u => f (-u)) =ᶠ[𝓝 (0 : ℂ)] fun u => -f u :=
    KYNativeZInverseOdd.odd_of_marked_inverse G F e hc he hf hd hInv
  have hOddReal : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), f (-(t : ℂ)) = -f (t : ℂ) := by
    have hT : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
      have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto
      simpa only [Complex.ofReal_zero] using ht
    exact (hT.eventually hOdd).filter_mono nhdsWithin_le_nhds
  have hSmall : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ^ 2 < r ε :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt (continuous_pow 2) continuous_const).mem_nhds
      (show (0 : ℝ) ^ 2 < r ε by simpa using hrε))
  filter_upwards [self_mem_nhdsWithin, hSmall, hOddReal] with t ht htSmall htOdd
  obtain ⟨s, hs, hrs⟩ := intermediate_value_Icc hε.le (hrCont.mono hb)
    (show t ^ 2 ∈ Icc (r 0) (r ε) from ⟨by rw [hrZero]; exact sq_nonneg t, htSmall.le⟩)
  have hsPos : 0 < s := by
    refine lt_of_le_of_ne hs.1 ?_
    intro heq
    rw [← heq, hrZero] at hrs
    exact (sq_pos_of_ne_zero (ne_of_gt (show 0 < t from ht))).ne' hrs.symm
  have hsBall : s ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  obtain ⟨hqSrc, hqInv⟩ := hGoodBall hsBall
  let q := diskMap G F e (ζ s)
  let u := zeroChart q
  have hPhysical : BranchProjection.branch q = ((r s : ℂ) : OnePoint ℂ) := by
    change BranchProjection.branch (point G F (e (ThinPartCayleySchwarz.fromDisk
      UpperHalfPlane.I (toDisk UpperHalfPlane.I (axisLine s))))) = _
    rw [fromDisk_toDisk]
    rcases he with hOne | hRot
    · rw [hOne]
      exact hrBranch s (hb hs)
    · rw [hRot, OctagonFirstSheetImage.point_rotation, BranchProjection.branch_even]
      exact hrBranch s (hb hs)
  have huMem : u ∈ CurveAtlas.parameters .zero := by
    have hU := (zeroChart).map_source hqSrc
    rwa [CurveAtlas.chart_target] at hU
  have huBranch := BranchProjection.zero_branch_parameter u huMem
  rw [show (zeroChart).symm u = q from (zeroChart).left_inv hqSrc] at huBranch
  have hSquare : u ^ 2 = (t : ℂ) ^ 2 := by
    have h := OnePoint.coe_injective (huBranch.symm.trans hPhysical)
    rw [hrs, Complex.ofReal_pow] at h
    exact h
  have hF : f u = ζ s := hqInv
  have hρ : ζ s = (axisRadius s : ℂ) := disk_axis_eq s
  have hρPos : 0 < axisRadius s := by
    unfold axisRadius
    exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hsPos)) (by positivity)
  refine ⟨axisRadius s ^ 2, sq_pos_of_ne_zero hρPos.ne', ?_⟩
  rw [Complex.ofReal_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hSquare with hPlus | hMinus
  · rw [hPlus, hρ] at hF
    rw [hF]
  · rw [hMinus, htOdd, hρ] at hF
    calc
      f (t : ℂ) ^ 2 = (-f (t : ℂ)) ^ 2 := by ring
      _ = (axisRadius s : ℂ) ^ 2 := by rw [hF]

end Bolza.KYBall.KYNativeZAxisRay

#print axioms Bolza.KYBall.KYNativeZAxisRay.positive_ray
