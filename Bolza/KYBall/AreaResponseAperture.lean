/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.AreaResponseVariancePointwise
import Bolza.KYBall.Budgets

noncomputable section

namespace Bolza.KYBall.AreaResponseAperture

open GluedCurve MeasureTheory Metric WPNativeBolzaEvaluation
open AreaResponseVariancePointwise
open scoped BigOperators ENNReal

theorem round_unit (p : Space) : (∑ i, Budgets.round p i ^ 2) = 1 := by
  have hn : ‖(SphereMarking.surface p).val‖ = 1 := by
    simpa only [mem_sphere_zero_iff_norm] using (SphereMarking.surface p).property
  change (∑ i, (SphereMarking.surface p).val i ^ 2) = 1
  rw [← EuclideanSpace.real_norm_sq_eq, hn, one_pow]

/-- The KY aperture estimate, with the harmonic direction
identities on the literal coefficient chart. -/
theorem aperture_of_upstream {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}
    {P : Inputs.Frame G A} (bounds : Inputs.Bounds P) {x y : Fin 3 → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hr : (∑ i : Fin 3, (x i ^ 2 + y i ^ 2)) = t ^ 2)
    (hGram : ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G,
      Gram (fun i => Inputs.mu G i p) (Budgets.round p))
    (hν : ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G, T3NativeFullEnergy.nativeMu G x y p =
      combine (fun i => Inputs.mu G i p) x + Complex.I * combine (fun i => Inputs.mu G i p) y) :
    Statement.k G x y ≤ 0.535 * t := by
  have hnonneg : 0 ≤ 0.535 * t := mul_nonneg (by norm_num) ht
  have hae : ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G,
      ‖T3NativeFullEnergy.nativeMu G x y p‖ ≤ 0.535 * t := by
    filter_upwards [bounds.beltrami, hGram, hν] with p hs hg hp
    let z := fun i => Inputs.mu G i p
    have hS0 : 0 ≤ Inputs.S G p := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hdir (ξ : Fin 3 → ℝ) :
        ‖combine z ξ‖ ^ 2 ≤ Inputs.S G p * (∑ i, ξ i ^ 2) / 2 := by
      have h := direction_sq_of_gram z (Budgets.round p) ξ hg
      change _ = Inputs.S G p * ((∑ i, ξ i ^ 2) -
        AreaResponseVarianceAlgebra.dot ξ (Budgets.round p) ^ 2) at h
      nlinarith only [h,
        mul_nonneg hS0 (sq_nonneg (AreaResponseVarianceAlgebra.dot ξ (Budgets.round p)))]
    have hx := hdir x
    have hy := hdir y
    have hsum : ‖combine z x‖ ^ 2 + ‖combine z y‖ ^ 2 ≤ (0.378 : ℝ) ^ 2 * t ^ 2 := by
      rw [Finset.sum_add_distrib] at hr
      have hmul := mul_le_mul_of_nonneg_right hs (sq_nonneg t)
      calc
        _ ≤ Inputs.S G p * (∑ i, x i ^ 2) / 2 + Inputs.S G p * (∑ i, y i ^ 2) / 2 :=
          add_le_add hx hy
        _ = Inputs.S G p * t ^ 2 / 2 := by rw [← hr]; ring
        _ ≤ _ := by linarith only [hmul]
    have hsquare : (‖combine z x‖ + ‖combine z y‖) ^ 2 ≤ (0.535 * t) ^ 2 := by
      nlinarith only [hsum, sq_nonneg (‖combine z x‖ - ‖combine z y‖), sq_nonneg t]
    rw [hp]
    exact (norm_add_le _ _).trans (by
      rw [norm_mul, Complex.norm_I, one_mul]
      exact (sq_le_sq₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) hnonneg).mp hsquare)
  have h := eLpNormEssSup_le_of_ae_bound hae
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hnonneg)

end Bolza.KYBall.AreaResponseAperture
