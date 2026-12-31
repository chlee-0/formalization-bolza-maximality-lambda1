/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZEulerTail

/-! The coefficient at the cutoff controls the complex Euler tail on a
closed disk of radius strictly smaller than one. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZComplexEulerTail

open Finset Polynomial
open ThinPartVertexBetaMoments (beta)
open ThinPartVertexEulerIntegral (euler euler_eq_series_of_summable_norm
  weightedTerm weightedTerm_norm_integral)
open private coefficient_nonneg coefficient_succ from Bolza.KYBall.KYNativeZEulerTail

private theorem coefficient_antitone {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hab : a * b ≤ c) (hslope : a + b ≤ c + 1) :
    Antitone (ordinaryHypergeometricCoefficient a b c) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [coefficient_succ a b c hc]
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hlinear := mul_nonneg (sub_nonneg.mpr hslope) hn
  have hratio : (a + n) * (b + n) ≤ (c + n) * ((n : ℝ) + 1) := by
    nlinarith only [hlinear, hab]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hratio (coefficient_nonneg ha hb hc n)

/-- Analytic remainder used for the complex evaluations on the Gauss node boxes. -/
theorem remainder_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hbc : b < c)
    (hab : a * b ≤ c) (hslope : a + b ≤ c + 1)
    (N : ℕ) {w : ℂ} {r : ℝ} (hw : ‖w‖ ≤ r) (hr : r < 1) :
    ‖euler a b c w - ∑ n ∈ range N,
        ((ordinaryHypergeometricCoefficient a b c n : ℝ) : ℂ) * w ^ n‖ ≤
      ordinaryHypergeometricCoefficient a b c N * r ^ N / (1 - r) := by
  let k := ordinaryHypergeometricCoefficient a b c
  let f (n : ℕ) : ℂ := (k n : ℂ) * w ^ n
  have hc := hb.trans hbc
  have hGap := sub_pos.mpr hbc
  have hk : ∀ n, 0 ≤ k n := coefficient_nonneg ha hb hc
  have hmono : Antitone k := coefficient_antitone ha hb hc hab hslope
  have hr₀ := (norm_nonneg w).trans hw
  have hgeom : Summable (fun n : ℕ => r ^ n) :=
    summable_geometric_of_abs_lt_one (by rwa [abs_of_nonneg hr₀])
  have hBound {m n : ℕ} (hmn : m ≤ n) : ‖f n‖ ≤ k m * r ^ n := by
    simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hk n), norm_pow]
    exact mul_le_mul (hmono hmn) (pow_le_pow_left₀ (norm_nonneg w) hw n)
      (pow_nonneg (norm_nonneg w) n) (hk m)
  have hfn : Summable (fun n => ‖f n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => hBound (Nat.zero_le _))
      (hgeom.mul_left (k 0))
  have hWeight : Summable (fun n => ∫ t in (0 : ℝ)..1, ‖weightedTerm a b c w n t‖) := by
    have hNorm (n : ℕ) : ‖f n‖ = k n * ‖w‖ ^ n := by
      simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hk n), norm_pow]
    have heq (n : ℕ) :
        (∫ t in (0 : ℝ)..1, ‖weightedTerm a b c w n t‖) = beta b (c - b) * ‖f n‖ := by
      rw [weightedTerm_norm_integral a b c ha hb hGap, hNorm]
      exact mul_assoc (beta b (c - b)) (k n) (‖w‖ ^ n)
    simpa only [heq] using hfn.mul_left (beta b (c - b))
  have hf : Summable f := hfn.of_norm
  have hTail : Summable (fun n : ℕ => ‖f (n + N)‖) := (summable_nat_add_iff N).2 hfn
  have hTailGeom : Summable (fun n : ℕ => k N * r ^ (n + N)) :=
    ((summable_nat_add_iff N).2 hgeom).mul_left (k N)
  change ‖euler a b c w - ∑ n ∈ range N, f n‖ ≤ k N * r ^ N / (1 - r)
  rw [euler_eq_series_of_summable_norm a b c hb hGap w (hw.trans_lt hr) hWeight]
  change ‖(∑' n, f n) - ∑ n ∈ range N, f n‖ ≤ _
  rw [← hf.sum_add_tsum_nat_add N, add_sub_cancel_left]
  calc
    ‖∑' n : ℕ, f (n + N)‖ ≤ ∑' n : ℕ, ‖f (n + N)‖ :=
      norm_tsum_le_tsum_norm hTail
    _ ≤ ∑' n : ℕ, k N * r ^ (n + N) :=
      hTail.tsum_le_tsum (fun n => hBound (by omega)) hTailGeom
    _ = k N * r ^ N / (1 - r) := by
      simp_rw [pow_add]
      rw [tsum_mul_left, tsum_mul_right, tsum_geometric_of_lt_one hr₀ hr, div_eq_mul_inv]
      ring

end Bolza.KYBall.KYNativeZComplexEulerTail

#print axioms Bolza.KYBall.KYNativeZComplexEulerTail.remainder_le
