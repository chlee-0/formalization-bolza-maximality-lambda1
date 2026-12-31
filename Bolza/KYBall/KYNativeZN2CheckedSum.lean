/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZN2Checked00To02
import Bolza.KYBall.KYNativeZN2Checked03To05
import Bolza.KYBall.KYNativeZN2Checked06To08
import Bolza.KYBall.KYNativeZN2Checked09To11
import Bolza.KYBall.KYNativeZN2Checked12To14
import Bolza.KYBall.KYNativeZN2Checked15To17
import Bolza.KYBall.KYNativeZN2Checked18To20
import Bolza.KYBall.KYNativeZN2Checked21To22
import Bolza.KYBall.KYNativeZN2Integral

namespace Bolza.KYBall.KYNativeZN2CheckedSum

open Set MeasureTheory GluedCurve Bolza.WPNativeBolzaEvaluation
open scoped UpperHalfPlane BigOperators
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open KYNativeZN2Sample (SampleChecked)
open KYNativeZN2Literal
open KYNativeZN2Checked00To02
open KYNativeZN2Checked03To05
open KYNativeZN2Checked06To08
open KYNativeZN2Checked09To11
open KYNativeZN2Checked12To14
open KYNativeZN2Checked15To17
open KYNativeZN2Checked18To20
open KYNativeZN2Checked21To22

private theorem all_nodes : ∀ i j, SampleChecked (sampleLo i j) (sampleHi i j) i j := by
  intro i
  fin_cases i
  · exact nodes_00
  · exact nodes_01
  · exact nodes_02
  · exact nodes_03
  · exact nodes_04
  · exact nodes_05
  · exact nodes_06
  · exact nodes_07
  · exact nodes_08
  · exact nodes_09
  · exact nodes_10
  · exact nodes_11
  · exact nodes_12
  · exact nodes_13
  · exact nodes_14
  · exact nodes_15
  · exact nodes_16
  · exact nodes_17
  · exact nodes_18
  · exact nodes_19
  · exact nodes_20
  · exact nodes_21
  · exact nodes_22

private theorem all_subtotals : ∀ i, RowChecked i := by
  intro i
  fin_cases i
  · exact subtotal_00
  · exact subtotal_01
  · exact subtotal_02
  · exact subtotal_03
  · exact subtotal_04
  · exact subtotal_05
  · exact subtotal_06
  · exact subtotal_07
  · exact subtotal_08
  · exact subtotal_09
  · exact subtotal_10
  · exact subtotal_11
  · exact subtotal_12
  · exact subtotal_13
  · exact subtotal_14
  · exact subtotal_15
  · exact subtotal_16
  · exact subtotal_17
  · exact subtotal_18
  · exact subtotal_19
  · exact subtotal_20
  · exact subtotal_21
  · exact subtotal_22

theorem exact_sum_mem {c : ℝ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12)) :
    KYNativeZN2FiniteSum.exactSum c ∈ Icc (totalLo : ℝ) (totalHi : ℝ) := by
  have h := KYNativeZN2FiniteSum.exact_sum_enclosed hc sampleLo sampleHi all_nodes
  have hlo : (∑ i, subtotalLo i) = totalLo := by decide +kernel
  have hhi : (∑ i, subtotalHi i) = totalHi := by decide +kernel
  have hL : totalLo ≤ ∑ i, ∑ j, KYNativeZMassSum.contribLo i j (sampleLo i j) := by
    rw [← hlo]
    exact Finset.sum_le_sum fun i _ => (all_subtotals i).1
  have hU : (∑ i, ∑ j, KYNativeZMassSum.contribHi i j (sampleHi i j)) ≤ totalHi := by
    rw [← hhi]
    exact Finset.sum_le_sum fun i _ => (all_subtotals i).2
  exact ⟨(Rat.cast_le.mpr hL).trans h.1, h.2.trans (Rat.cast_le.mpr hU)⟩

theorem exact_sum_tolerance {c : ℝ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12)) :
    |KYNativeZN2FiniteSum.exactSum c - 7.006593| ≤ 1 / 20000 := by
  have h := exact_sum_mem hc
  have hlo : 7.006593 - 1 / 20000 ≤ (totalLo : ℝ) := by norm_num [totalLo, total]
  have hhi : (totalHi : ℝ) ≤ 7.006593 + 1 / 20000 := by norm_num [totalHi, total]
  exact abs_le.mpr ⟨by linarith only [h.1, hlo], by linarith only [h.2, hhi]⟩

theorem native_tolerance (G : Geometry) (hS : S_B) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ) {c : ℝ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (hGerm : KYNativeZIntegral.MarkedInverseOnSquare G F e c) :
    |(∫ p, KYNativeZN2Integral.rawDensity G c p ∂BolzaSpectralInput.nativeVolume G) -
      7.006593| ≤ 0.0000500165 :=
  KYNativeZN2Integral.native_tolerance G hS F e hc hGerm (exact_sum_tolerance hc)

/-- Read the checked raw integral at the normalization scale used by the
signed moment bounds. -/
theorem rawScale_tolerance (G : Geometry) (hS : S_B) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ) {c : ℝ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (hGerm : KYNativeZIntegral.MarkedInverseOnSquare G F e c) :
    |Bolza.Ac0060KyNineIntegrands.Native.rawScale G c ^ 2 - 7.006593| ≤ 0.0000500165 := by
  have h := native_tolerance G hS F e hc hGerm
  rwa [KYNativeZN2Integral.integral_rawDensity_eq_scale_sq G hS c] at h

end Bolza.KYBall.KYNativeZN2CheckedSum

#print axioms Bolza.KYBall.KYNativeZN2CheckedSum.exact_sum_mem
#print axioms Bolza.KYBall.KYNativeZN2CheckedSum.exact_sum_tolerance
#print axioms Bolza.KYBall.KYNativeZN2CheckedSum.native_tolerance
#print axioms Bolza.KYBall.KYNativeZN2CheckedSum.rawScale_tolerance
