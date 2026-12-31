/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.FirstEnclosureSector
import Bolza.SpectralTrace.FirstEnclosureJoin
import Bolza.KYBall.AreaResponseMemberData
import Bolza.KYBall.AreaResponseOperator
import Bolza.KYBall.AreaResponseCurvature
import Bolza.KYBall.AreaResponseMargins
import Bolza.KYBall.Budgets

noncomputable section

namespace Bolza.KYBall.AreaResponseMemberOperator

open GluedCurve MeasureTheory WPNativeBolzaEvaluation NativeRegionTwoFamily
open AreaResponseL2 AreaResponseMemberData
open scoped ENNReal BigOperators

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}
variable {x y : Fin 3 → ℝ} {hS : S_B} {hs : T3NativeAnalyticInputsBoundEq.bound x y < 1}
variable {m : MemberCover G x y hS hs}

/-- The two operator estimates transferred to the literal member density and
the variance term used by the K6 budget. -/
theorem estimates (forms : Surface.Forms A m) (t : ℝ)
    (hbase : Reference.ReferenceArea G) (harea : Surface.MemberArea m)
    (hradial : (∑ i : Fin 3, (x i ^ 2 + y i ^ 2)) = t ^ 2)
    (hk : Statement.k G x y ≤ 0.161) :
    Budgets.c G x y * Inputs.l2 G (Surface.d m) ≤ Inputs.l2 G (Budgets.w0 G x y t) ∧
    Inputs.l2 G (fun p => Budgets.c G x y * BolzaSpectralInput.lambdaB G A * Surface.d m p +
      3 * Budgets.w0 G x y t p) ≤ 0.85 * Inputs.l2 G (Budgets.w0 G x y t) := by
  let μ := BolzaSpectralInput.nativeVolume G
  letI : IsFiniteMeasure μ := volume_finite G
  let a : ℝ := 4 * Real.pi
  have ha : a ≠ 0 := by dsimp [a]; positivity
  let c := Budgets.c G x y
  let lambdaB := BolzaSpectralInput.lambdaB G A
  let b := (1 - Statement.k G x y) * lambdaB / (2 * (1 + Statement.k G x y))
  let P := center μ a
  let M := multiplier μ (weight m) (weight_memLp forms) (weight_norm A m)
  let d := (d_memLp forms).toLp (Surface.d m)
  let w := (w_memLp G hS x y hs).toLp (Surface.w G x y)
  have hweight : MemLp (weight m) 2 μ :=
    MemLp.of_bound (μ := μ) (weight_meas forms) 1 (weight_norm A m)
  have hvMem : MemLp (fun p => 1 - weight m p) 2 μ :=
    (memLp_const (p := 2) (μ := μ) (1 : ℝ)).sub hweight
  let v := hvMem.toLp (fun p => 1 - weight m p)
  have hdAE : (d : Space → ℝ) =ᵐ[μ] Surface.d m := (d_memLp forms).coeFn_toLp
  have hwAE : (w : Space → ℝ) =ᵐ[μ] Surface.w G x y := (w_memLp G hS x y hs).coeFn_toLp
  have hvAE : (v : Space → ℝ) =ᵐ[μ] fun p => 1 - weight m p := hvMem.coeFn_toLp
  have hd : P d = d := center_fixed μ a d
    ((integral_congr_ae hdAE).trans (d_integral forms hbase harea))
  have hw₀ : (P w : Space → ℝ) =ᵐ[μ] Budgets.w0 G x y t := by
    have hmean : (∫ p, w p ∂μ) = t ^ 2 :=
      (integral_congr_ae hwAE).trans ((w_integral G x y).trans hradial)
    filter_upwards [center_ae μ a w, hwAE] with p hp hwp
    simpa only [Budgets.w0, a, hmean, hwp] using hp
  have hMd : (M d : Space → ℝ) =ᵐ[μ] fun p => weight m p * Surface.d m p := by
    filter_upwards [multiplier_ae μ (weight m) (weight_memLp forms) (weight_norm A m) d,
      hdAE] with p hmul hdp
    exact hmul.trans (congrArg (fun z : ℝ => weight m p * z) hdp)
  have hv : v = w + M d := by
    apply Lp.ext
    filter_upwards [hvAE, hwAE, hMd, Lp.coeFn_add w (M d)] with p hvp hwp hmp hsum
    rw [hvp, hsum, Pi.add_apply, hwp, hmp]
    exact area_identity m p
  let q := (∫ p, v p ∂μ) / a
  have hψ : Reference.value G A (AreaResponseCurvatureTest.lift A m q) = P v := by
    apply Lp.ext
    filter_upwards [AreaResponseCurvatureTest.lift_ae A m q, center_ae μ a v, hvAE]
      with p htest hp hvp
    rw [htest, hp, hvp] <;> rfl
  have hz : (∫ p, Reference.value G A (AreaResponseCurvatureTest.lift A m q) p ∂μ) = 0 := by
    rw [hψ]
    exact center_mean μ a ha hbase v
  have hpair : b * ‖P v‖ ^ 2 ≤ -inner ℝ d (P v) := by
    rw [← hψ]
    exact AreaResponseCurvature.pair_bound forms d hdAE q hz
  have hMbound (f : Lp ℝ 2 μ) :
      c * ‖f‖ ^ 2 ≤ inner ℝ (M f) f ∧ inner ℝ (M f) f ≤ ‖f‖ ^ 2 :=
    multiplier_bounds μ (weight m) (weight_memLp forms) (weight_norm A m) c
      (ae_of_all _ fun p => (weight_bounds A m p).1)
      (ae_of_all _ fun p => (weight_bounds A m p).2) f
  obtain ⟨hb, hbTop, hc⟩ := AreaResponseMargins.bounds G A ENNReal.toReal_nonneg hk
  obtain ⟨hl, hu⟩ := SpectralTrace.FirstEnclosureJoin.first_enclosure G A
  have ho := AreaResponseOperator.response_bounds P M d v w b c lambdaB
    (center_symm μ a)
    (fun f => center_fixed μ a (P f) (center_mean μ a ha hbase f))
    (fun f g => multiplier_symm μ (weight m) (weight_memLp forms) (weight_norm A m) (P f) (P g))
    (fun f _ => hMbound f) hd hv hb hpair hbTop hc hl hu
  have hsumAE :
      ((c * lambdaB) • d + (3 : ℝ) • P w : Lp ℝ 2 μ) =ᵐ[μ]
        (fun p => c * lambdaB * Surface.d m p + 3 * Budgets.w0 G x y t p) := by
    filter_upwards [Lp.coeFn_add ((c * lambdaB) • d) ((3 : ℝ) • P w),
      Lp.coeFn_smul (c * lambdaB) d, Lp.coeFn_smul (3 : ℝ) (P w), hdAE, hw₀]
      with p hsum hsd hsw hdp hwp
    simp only [hsum, Pi.add_apply, hsd, hsw, Pi.smul_apply, smul_eq_mul, hdp, hwp]
  rw [norm_of_ae μ d _ hdAE, norm_of_ae μ (P w) _ hw₀, norm_of_ae μ _ _ hsumAE] at ho
  exact ho

end Bolza.KYBall.AreaResponseMemberOperator

#print axioms Bolza.KYBall.AreaResponseMemberOperator.estimates
