/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYChamberEulerBounds
import Bolza.KYBall.KYChamberCoordinateRadius
import Bolza.KYBall.KYNativeZN2CheckedSum
import Bolza.KYBall.SignedAlphaGlobalCap

/-! The analytic KY field cap on a supplied forward-square inverse,
using the certified normalization on the same native volume. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFieldCap

open GluedCurve MeasureTheory Set
open scoped BigOperators UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry S_B)
open MarkedFrameTypes (markedGeometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open KYNativeZChart (branch disk length)
open KYInverseSchwarzRows (lowerEuler)
open KYNativeZArea (density)
open KYNativeZIntegral (MarkedInverseOnSquare pullback)
open KYFrobeniusClosedField (closedEta_norm_sum)
open Bolza.Ac0060KyNineIntegrands (n2)
open Bolza.Ac0060KyNineIntegrands.Native (rawScale n2_pullback)
open ThinPartFermi (Plane)
open private point_image from Bolza.KYBall.TrialCertificate.SquareChart

local notation "sheet" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0
local notation "coords" => ThinPartRealModel.coordinates

private theorem density_positive {c q t : ℝ} (hc : 3 ≤ c)
    (hq : q ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < density c q t := by
  have hw := KYNativeZShortDensity.branch_fourth_re_lt_one (Ioo_subset_Icc_self hq) (Ioo_subset_Icc_self ht)
  have hbase : 0 < ‖1 - branch q t ^ 4‖ := norm_pos_iff.mpr
    (Complex.ne_zero_of_re_pos (by simpa only [Complex.sub_re, Complex.one_re] using sub_pos.mpr hw))
  have hEuler : 0 < ‖lowerEuler (branch q t ^ 4)‖ :=
    norm_pos_iff.mpr (Complex.ne_zero_of_re_pos
      (NativeChamberSchwarzEulerNonzero.euler_re_pos (1 / 8) (1 / 4) (7 / 8)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (branch q t ^ 4) hw))
  have hz : ‖disk c q t‖ < 1 := (KYNativeZDiskUniform.disk_norm_le hc
    (Ioo_subset_Icc_self hq) (Ioo_subset_Icc_self ht)).trans_lt (by norm_num)
  have hpow : 0 < 1 - ‖disk c q t‖ ^ 2 := by
    have h := (sq_lt_sq₀ (norm_nonneg (disk c q t)) zero_le_one).mpr hz
    linarith only [h]
  have hlen : 0 < length q t := Real.sqrt_pos.mpr (by positivity)
  have hc₀ : 0 < c := (by norm_num : (0 : ℝ) < 3).trans_le hc
  have hroot : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  unfold density
  exact div_pos (mul_pos (by norm_num) hq.1)
    (mul_pos (mul_pos (mul_pos hroot hlen) (by linarith))
      (mul_pos (mul_pos (mul_pos hc₀ hbase) (pow_pos hEuler 4)) (pow_pos hpow 2)))

theorem point_cap (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ) {c q t : ℝ}
    (hc₃ : 3 ≤ c) (hc₂ : c ^ 2 ≤ 9.9) (hn : 0 < rawScale G c)
    (hn₁ : 1 ≤ 0.378 * rawScale G c)
    (hGerm : MarkedInverseOnSquare G F e c)
    (hq : q ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    Inputs.S G ((sheet).symm (coords (branch q t))) ≤ 2 * (0.378 : ℝ) ^ 2 := by
  have hc₀ : 0 < c := (by norm_num : (0 : ℝ) < 3).trans_le hc₃
  have hr : ‖branch q t‖ ^ 2 ≤ 2 - Real.sqrt 3 := by
    rw [← KYNativeZRecordPoint.recordPoint_readout hq ht]
    obtain ⟨h₁, h₂, h₃⟩ := ThinPartGnomonicChamber.chamberPoint_bijOn.1
      (KYNativeZRecordPoint.recordPoint_mem hq ht)
    exact KYChamberCoordinateRadius.norm_sq_le ⟨h₁.le, h₂.le, h₃.le⟩
  have hz : ‖disk c q t‖ ≤ 1 :=
    (KYNativeZDiskUniform.disk_norm_le hc₃ (Ioo_subset_Icc_self hq) (Ioo_subset_Icc_self ht)).trans (by norm_num)
  let s := (1 - ‖disk c q t‖ ^ 2) ^ 2 *
    ‖lowerEuler (branch q t ^ 4)‖ ^ 4 * (1 + ‖branch q t‖ ^ 2)
  have hRaw := n2_pullback G F e hc₀ hGerm hq ht
  have hPos := density_positive hc₃ hq ht
  have hS : Inputs.S G ((sheet).symm (coords (branch q t))) = 2 * s ^ 2 / rawScale G c ^ 2 := by
    rw [n2, closedEta_norm_sum _ _ hz] at hRaw
    change 96 * density c q t * (2 * s ^ 2) / 3 =
      96 * (density c q t * (rawScale G c ^ 2 * Inputs.S G ((sheet).symm (coords (branch q t))) / 3)) at hRaw
    have hWeighted : 2 * s ^ 2 = rawScale G c ^ 2 * Inputs.S G ((sheet).symm (coords (branch q t))) := by
      apply mul_left_cancel₀ hPos.ne'
      linear_combination hRaw / 32
    exact (eq_div_iff (pow_ne_zero 2 hn.ne')).mpr (by rw [mul_comm, ← hWeighted])
  obtain ⟨hLower, hEuler⟩ := KYChamberEulerBounds.analytic_inputs hr hc₀ hc₂
    (KYNativeZChart.disk_sq c q t hc₀)
  exact KYChamberBeltramiCap.normalized_cap (norm_nonneg _) hr hLower
    (by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hz 2)
    (pow_nonneg (norm_nonneg _) _) hEuler hn hn₁ hS

theorem cap_ae {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
    (e : ℍ ≃ᵢ ℍ) (hS : S_B) {c : ℝ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (hGerm : MarkedInverseOnSquare markedGeometry F e c) :
    ∀ᵐ p ∂BolzaSpectralInput.nativeVolume markedGeometry, Inputs.S markedGeometry p ≤ 2 * (0.378 : ℝ) ^ 2 := by
  have hc₃ : 3 ≤ c := (by norm_num : (3 : ℝ) ≤ 3125365948503 / 10^12).trans hc.1
  have hc₂ : c ^ 2 ≤ 9.9 := (pow_le_pow_left₀ (by linarith : 0 ≤ c) hc.2 2).trans (by norm_num)
  have hn : 0 < rawScale markedGeometry c := inv_pos.mpr
    (mul_pos (by linarith) (inv_pos.mpr (T3NativeWPUnits.scale_pos markedGeometry)))
  have hN := abs_le.mp (KYNativeZN2CheckedSum.rawScale_tolerance markedGeometry hS F e hc hGerm)
  have hNorm : 2.646 ≤ rawScale markedGeometry c := by
    apply (sq_le_sq₀ (by norm_num) hn.le).mp
    linarith only [hN.1]
  have hn₁ : 1 ≤ 0.378 * rawScale markedGeometry c := by linarith only [hNorm]
  apply SignedAlphaGlobalCap.cap_ae_of_first_sheet
  intro y hy
  have hp : (sheet) y ∈ coords '' ThinPartChamberTopology.domain := by
    rw [← ThinPartPromotedSheets.charts_target firstInclusion firstInclusion_openEmbedding (0 : Fin 2)]
    exact (sheet).map_source hy
  rw [← point_image] at hp
  obtain ⟨x, hx, hxy⟩ := hp
  let q := Real.sqrt x.1
  have hq : q ∈ Ioo (0 : ℝ) 1 := ⟨Real.sqrt_pos.mpr hx.1.1,
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).mpr (by simpa using hx.1.2)⟩
  have he : coords (branch q x.2) = (sheet) y := by
    rw [← KYNativeZPlanarAlignment.point_eq_branch, show q ^ 2 = x.1 from Real.sq_sqrt hx.1.1.le]
    exact hxy
  have h := point_cap markedGeometry F e hc₃ hc₂ hn hn₁ hGerm hq hx.2
  simpa only [he, (sheet).left_inv hy] using h

end Bolza.KYBall.KYNativeZFieldCap

#print axioms Bolza.KYBall.KYNativeZFieldCap.point_cap
#print axioms Bolza.KYBall.KYNativeZFieldCap.cap_ae
