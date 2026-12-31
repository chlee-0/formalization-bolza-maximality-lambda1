/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeTrialEnergyTransfer

/-! Normalize the actual H¹ trial to apply the SG quadrature bound. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZSGNormalization

open GluedCurve MeasureTheory
open WPNativeBolzaEvaluation (Geometry)
open NativeTrialEnergyTransfer (trialEnergy)
open BoundCertificate.NativeVariation (coefficient)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "μ[" G "]" => BolzaSpectralInput.nativeVolume G

theorem trialEnergy_smul (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (u : Fin 3 → Reference.H1 G A) (a : ℝ) :
    trialEnergy G A (fun i => a • u i) = a ^ 2 * trialEnergy G A u := by
  obtain ⟨L, _, hRaw, _, _, _, _, _, _⟩ := T3NativeFullEnergy.admission G A
  have hScale (i : Fin 3) : ∀ᵐ p ∂μ[G],
      coefficient (G := G) (A := A) (a • u i) p =
        a • coefficient (G := G) (A := A) (u i) p := by
    filter_upwards [hRaw (a • u i), hRaw (u i)] with p h₁ h₂
    change L (a • u i) p = coefficient (G := G) (A := A) (a • u i) p at h₁
    change L (u i) p = coefficient (G := G) (A := A) (u i) p at h₂
    rw [← h₁, ← h₂, map_smul, Pi.smul_apply]
  have hDensity : ∀ᵐ p ∂μ[G], Inputs.S G p * (∑ i : Fin 3,
      4 * ‖coefficient (G := G) (A := A) (a • u i) p‖ ^ 2) =
      a ^ 2 * (Inputs.S G p * ∑ i : Fin 3, 4 * ‖coefficient (G := G) (A := A) (u i) p‖ ^ 2) := by
    filter_upwards [ae_all_iff.mpr hScale] with p hp
    calc
      _ = Inputs.S G p * ∑ i : Fin 3,
          a ^ 2 * (4 * ‖coefficient (G := G) (A := A) (u i) p‖ ^ 2) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hp i, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        ring
      _ = _ := by rw [← Finset.mul_sum]; ring
  unfold trialEnergy
  rw [integral_congr_ae hDensity, integral_const_mul]
  ring

/-- The normalized H¹ trial satisfies the SG energy bound whenever its
unnormalized energy satisfies the raw integral identity and the SG row bound. -/
theorem normalized_energy_bound (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (u : Fin 3 → Reference.H1 G A) {a m n I : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hScale : a ^ 2 * m ^ 2 = 1)
    (hEnergy : n ^ 2 * trialEnergy G A u = (2 / 3) * I)
    (hBound : 2 * I / (3 * n ^ 2 * m ^ 2) < 1.7789) :
    trialEnergy G A (fun i => a • u i) < 1.7789 := by
  have hDen : 0 < 3 * n ^ 2 * m ^ 2 := by positivity
  have hScaled : trialEnergy G A (fun i => a • u i) * (3 * n ^ 2 * m ^ 2) <
      1.7789 * (3 * n ^ 2 * m ^ 2) := by
    calc
      trialEnergy G A (fun i => a • u i) * (3 * n ^ 2 * m ^ 2) =
          (3 * (a ^ 2 * m ^ 2)) * (n ^ 2 * trialEnergy G A u) := by
        rw [trialEnergy_smul]
        ring
      _ = 2 * I := by
        rw [hScale, hEnergy]
        ring
      _ < 1.7789 * (3 * n ^ 2 * m ^ 2) := (div_lt_iff₀ hDen).mp hBound
  exact (mul_lt_mul_iff_right₀ hDen).mp (by simpa only [mul_comm (3 * n ^ 2 * m ^ 2)] using hScaled)

end Bolza.KYBall.KYNativeZSGNormalization

#print axioms Bolza.KYBall.KYNativeZSGNormalization.trialEnergy_smul
#print axioms Bolza.KYBall.KYNativeZSGNormalization.normalized_energy_bound
