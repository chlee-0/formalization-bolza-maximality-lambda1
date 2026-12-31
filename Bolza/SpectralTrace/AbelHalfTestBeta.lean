/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.AbelHalfTestPrimitive
import Bolza.SpectralTrace.AbelInversionBeta
import Bolza.SpectralTrace.AbelInversionHorocycle
import Bolza.SpectralTrace.AbelInversionPrimitive
import Mathlib.MeasureTheory.Integral.Prod

/-! The beta exchange for the literal triangular inverse, away from the centre. -/

noncomputable section

open MeasureTheory Set

namespace Bolza.SpectralTrace.AbelHalfTestBeta

open AbelInversionBasic (abel phi)
open AbelInversionTest (pointPairArg testQ)
open AbelTriangularHalfTest (triangular phi_eq_triangular_integral)

/-- The two half-integrals over a bounded triangle. The density can jump at
the upper endpoint, since the exchange uses its integrability on the open interval. -/
theorem beta_exchange {u U : ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (hfi : IntegrableOn f (Ioo u U)) (hn : ∀ v ∈ Ioo u U, 0 ≤ f v) :
    (∫ w in Ioo u U, (∫ v in Ioo w U, f v / Real.sqrt (v - w)) / Real.sqrt (w - u)) =
      Real.pi * ∫ v in Ioo u U, f v := by
  let μ : Measure ℝ := volume.restrict (Ioo u U)
  let D : Set (ℝ × ℝ) := {p | p.2 < p.1}
  let K : ℝ × ℝ → ℝ := fun p => f p.1 / (Real.sqrt (p.2 - u) * Real.sqrt (p.1 - p.2))
  let H := D.indicator K
  have hD : MeasurableSet D := measurableSet_lt measurable_snd measurable_fst
  have hK : Measurable K := by
    unfold K
    exact (hf.comp measurable_fst).div (by fun_prop)
  have hH : Measurable H := hK.indicator hD
  have hright (v : ℝ) :
      (fun w => H (v, w)) = (Iio v).indicator (fun w => K (v, w)) := by
    funext w
    rfl
  have hrestrict (v : ℝ) (hv : v ∈ Ioo u U) : μ.restrict (Iio v) = volume.restrict (Ioo u v) := by
    rw [show μ = volume.restrict (Ioo u U) by rfl, Measure.restrict_restrict measurableSet_Iio]
    congr 1
    ext w
    exact ⟨fun hw => ⟨hw.2.1, hw.1⟩, fun hw => ⟨hw.2, hw.1, hw.2.trans hv.2⟩⟩
  have hslice (v : ℝ) (hv : v ∈ Ioo u U) :
      Integrable (fun w => H (v, w)) μ ∧ (∫ w, H (v, w) ∂μ) = f v * Real.pi := by
    rw [hright v, integrable_indicator_iff measurableSet_Iio, integral_indicator measurableSet_Iio]
    change Integrable (fun w => K (v, w)) (μ.restrict (Iio v)) ∧
      (∫ w, K (v, w) ∂μ.restrict (Iio v)) = _
    rw [hrestrict v hv]
    let B : ℝ → ℝ := fun w => 1 / (Real.sqrt (w - u) * Real.sqrt (v - w))
    have hB : (∫ w in Ioo u v, B w) = Real.pi := AbelInversionBeta.integral_beta_kernel hv.1
    have hBi : IntegrableOn B (Ioo u v) := by
      by_contra hi
      rw [integral_undef hi] at hB
      exact Real.pi_ne_zero hB.symm
    have hfactor : (fun w => K (v, w)) = fun w => f v * B w := by
      funext w
      simp only [K, B, div_eq_mul_inv, one_mul]
    rw [hfactor, integral_const_mul, hB]
    exact ⟨hBi.const_mul _, rfl⟩
  have hint : Integrable H (μ.prod μ) := by
    apply (integrable_prod_iff hH.aestronglyMeasurable).2
    refine ⟨?_, (hfi.mul_const Real.pi).congr ?_⟩
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with v hv
      exact (hslice v hv).1
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with v hv
      have hnonneg (w : ℝ) : 0 ≤ H (v, w) := by
        by_cases hw : (v, w) ∈ D
        · rw [show H (v, w) = K (v, w) by exact indicator_of_mem hw _]
          exact div_nonneg (hn v hv) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        · rw [show H (v, w) = 0 by exact indicator_of_notMem hw _]
      have he (w : ℝ) : ‖H (v, w)‖ = H (v, w) := Real.norm_of_nonneg (hnonneg w)
      simp_rw [he]
      exact (hslice v hv).2.symm
  have hleft (w : ℝ) (hw : w ∈ Ioo u U) :
      (∫ v, H (v, w) ∂μ) = (∫ v in Ioo w U, f v / Real.sqrt (v - w)) / Real.sqrt (w - u) := by
    have hfun : (fun v => H (v, w)) = (Ioi w).indicator (fun v => K (v, w)) := by
      funext v
      rfl
    have hr : μ.restrict (Ioi w) = volume.restrict (Ioo w U) := by
      rw [show μ = volume.restrict (Ioo u U) by rfl, Measure.restrict_restrict measurableSet_Ioi]
      congr 1
      ext v
      exact ⟨fun hv => ⟨hv.1, hv.2.2⟩, fun hv => ⟨hv.1, hw.1.trans hv.1, hv.2⟩⟩
    rw [hfun, integral_indicator measurableSet_Ioi, show (∫ v, K (v, w) ∂μ.restrict (Ioi w)) =
      ∫ v in Ioo w U, K (v, w) by rw [hr], ← integral_div]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro v _
    dsimp [K]
    rw [div_div, mul_comm (Real.sqrt (v - w))]
  calc
    _ = ∫ w, ∫ v, H (v, w) ∂μ ∂μ :=
      setIntegral_congr_fun measurableSet_Ioo fun w hw => (hleft w hw).symm
    _ = ∫ v, ∫ w, H (v, w) ∂μ ∂μ :=
      (integral_integral_swap (f := fun v w => H (v, w)) hint).symm
    _ = ∫ v in Ioo u U, f v * Real.pi :=
      setIntegral_congr_fun measurableSet_Ioo fun v hv => (hslice v hv).2
    _ = _ := by rw [integral_mul_const, mul_comm]

/-- The Abel transform recovers the literal triangular test at every
positive point-pair argument below the cutoff. -/
theorem abel_phi_of_pos_lt {c R u : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R)
    (hu : 0 < u) (huU : u < pointPairArg R) :
    abel (phi (testQ (triangular c R))) u = testQ (triangular c R) u := by
  let U := pointPairArg R
  let Q := testQ (triangular c R)
  let f : ℝ → ℝ := fun v => c / Real.sqrt (v * (v + 4))
  have hfi : IntegrableOn f (Ioo u U) := by
    have hcont : ContinuousOn f (Icc u U) := by
      unfold f
      refine continuousOn_const.div (by fun_prop) ?_
      intro v hv
      exact (Real.sqrt_pos.2 (mul_pos (hu.trans_le hv.1) (by linarith [hu.trans_le hv.1]))).ne'
    exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hout : ∀ w, U ≤ w → phi Q w = 0 := fun w hw =>
    AbelInversionPrimitive.phi_eq_zero_of_le (fun _ hv => AbelInversionTest.testQ_eq_zero_of_lt
      (fun _ hs => AbelTriangularHalfTest.triangular_eq_zero hs) hv) hw
  have hbeta := beta_exchange (u := u) (U := U) (f := f) (by unfold f; fun_prop) hfi
    (fun _ _ => div_nonneg hc (Real.sqrt_nonneg _))
  calc
    abel (phi Q) u = ∫ w in Ioo u U, phi Q w / Real.sqrt (w - u) := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        Ioo_subset_Ioi_self
      intro w hw
      rw [hout w (le_of_not_gt fun h => hw.2 ⟨hw.1, h⟩), zero_div]
    _ = (∫ w in Ioo u U, (∫ v in Ioo w U, f v / Real.sqrt (v - w)) / Real.sqrt (w - u)) /
        Real.pi := by
      rw [← integral_div]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro w hw
      change phi Q w / Real.sqrt (w - u) =
        ((∫ v in Ioo w U, f v / Real.sqrt (v - w)) / Real.sqrt (w - u)) / Real.pi
      rw [show phi Q w = (∫ v in Ioo w U, f v / Real.sqrt (v - w)) / Real.pi from
        phi_eq_triangular_integral hR (hu.trans hw.1).le hw.2, div_div, div_div,
        mul_comm Real.pi]
    _ = Q u := by
      rw [hbeta, mul_comm, mul_div_cancel_right₀ _ Real.pi_ne_zero]
      exact AbelHalfTestPrimitive.integral_density_eq_testQ hR hu huU

/-- The Fourier integral sees the exact line test almost everywhere. -/
theorem abel_phi_pointPairArg_ae {c R : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R) :
    (fun s => abel (phi (testQ (triangular c R))) (pointPairArg s)) =ᵐ[(volume : Measure ℝ)]
      triangular c R := by
  have he : (triangular c R).Even := fun s => by simp only [triangular, abs_neg]
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with s hs
  have hu : 0 < pointPairArg s := by
    unfold pointPairArg
    linarith [Real.one_lt_cosh.mpr hs]
  by_cases hlt : pointPairArg s < pointPairArg R
  · rw [abel_phi_of_pos_lt hc hR hu hlt, AbelInversionTest.testQ_pointPairArg he]
  · have hge := le_of_not_gt hlt
    have hcosh : Real.cosh R ≤ Real.cosh s := by
      unfold pointPairArg at hge
      linarith
    have hsR : R ≤ |s| := by
      simpa only [abs_of_nonneg hR] using Real.cosh_le_cosh.mp hcosh
    rw [AbelInversionBasic.abel_eq_zero_of_le (M := pointPairArg R) (fun _ hv =>
        AbelInversionPrimitive.phi_eq_zero_of_le (fun _ ht => AbelInversionTest.testQ_eq_zero_of_lt
          (fun _ ha => AbelTriangularHalfTest.triangular_eq_zero ha) ht) hv.le) hge,
      triangular, max_eq_left (sub_nonpos.mpr hsR), mul_zero]

/-- The real horocycle integral recovers the triangular line test
almost everywhere in the length coordinate. -/
theorem integral_horocycle_ae {c R : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R) :
    (fun t => ∫ x : ℝ, phi (testQ (triangular c R)) (x ^ 2 + pointPairArg t))
      =ᵐ[(volume : Measure ℝ)] triangular c R := by
  filter_upwards [abel_phi_pointPairArg_ae hc hR] with t ht
  change (∫ x : ℝ, phi (testQ (triangular c R)) (x ^ 2 + pointPairArg t)) = triangular c R t
  rw [AbelInversionHorocycle.integral_sq_eq_abel]
  exact ht

end Bolza.SpectralTrace.AbelHalfTestBeta

#print axioms Bolza.SpectralTrace.AbelHalfTestBeta.beta_exchange
#print axioms Bolza.SpectralTrace.AbelHalfTestBeta.abel_phi_of_pos_lt
#print axioms Bolza.SpectralTrace.AbelHalfTestBeta.abel_phi_pointPairArg_ae
#print axioms Bolza.SpectralTrace.AbelHalfTestBeta.integral_horocycle_ae
