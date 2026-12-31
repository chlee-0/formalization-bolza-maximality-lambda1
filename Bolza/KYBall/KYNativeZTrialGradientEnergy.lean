/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeTrialEnergyTransfer
import Bolza.KYBall.NativeTrialTestSupport

/-! The classical weighted gradient on C¹ representatives of the native trial columns. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZTrialGradientEnergy

open GluedCurve MeasureTheory
open scoped ContDiff ENNReal Manifold
open WPNativeBolzaEvaluation (Geometry)
open BoundCertificate.NativeVariation (coefficient)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "μ[" G "]" => BolzaSpectralInput.nativeVolume G

/-- The squared classical native gradient in the selected orthonormal coframe. -/
def gradientSquare (G : Geometry) (f : Space → ℝ) (p : Space) : ℝ :=
  4 * ‖LocalMaximalityCurveH1Coefficient.raw MeasurableFrame.canonicalCover G.rho
    (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient f) p‖ ^ 2

/-- The weighted classical sum is integrable and computes the weighted
energy of the admitted native H¹ trial columns. -/
theorem energy_eq_integral (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (f : Fin 3 → Space → ℝ) (u : Fin 3 → Reference.H1 G A)
    (hf : ∀ i, ContMDiff P IR 1 (f i))
    (hu : ∀ i, ∀ᵐ p ∂μ[G], Reference.value G A (u i) p = f i p)
    {K : ℝ} (hCap : ∀ᵐ p ∂μ[G], Inputs.S G p ≤ K) :
    Integrable (fun p => Inputs.S G p * ∑ i, gradientSquare G (f i) p) μ[G] ∧
      NativeTrialEnergyTransfer.trialEnergy G A u =
        (2 / 3) * ∫ p, Inputs.S G p * ∑ i, gradientSquare G (f i) p ∂μ[G] := by
  obtain ⟨L, hL, hRaw, _, _, _, _, _, _⟩ := T3NativeFullEnergy.admission G A
  have hClassical (i : Fin 3) : ∀ᵐ p ∂μ[G],
      4 * ‖coefficient (G := G) (A := A) (u i) p‖ ^ 2 = gradientSquare G (f i) p := by
    have h := LocalMaximalityCurveH1Coefficient.raw_congr_ae MeasurableFrame.canonicalCover G.rho μ[G] _ _
      (NativeTrialTestSupport.gradient_of_c1_value G A (u i) (f i) (hf i) (hu i))
    filter_upwards [h] with p hp
    change coefficient (G := G) (A := A) (u i) p = _ at hp
    unfold gradientSquare
    rw [hp] <;> rfl
  have hWeak : ∀ᵐ p ∂μ[G], Inputs.S G p * (∑ i, 4 * ‖coefficient (G := G) (A := A) (u i) p‖ ^ 2) =
      Inputs.S G p * ∑ i, gradientSquare G (f i) p := by
    filter_upwards [ae_all_iff.mpr hClassical] with p hp
    simp only [hp]
  have hNorm (i : Fin 3) : MemLp (coefficient (G := G) (A := A) (u i)) 2 μ[G] :=
    MemLp.ae_eq (hRaw (u i)) (hL (u i))
  have hWeight := (NativeTrialMassTransfer.weight_memLp G hCap).1
  have hTerm (i : Fin 3) : Integrable
      (fun p => Inputs.S G p * (4 * ‖coefficient (G := G) (A := A) (u i) p‖ ^ 2)) μ[G] :=
    ((hNorm i).norm.integrable_sq.const_mul 4).mul_of_top_right hWeight
  have hSum : Integrable
      (fun p => Inputs.S G p * ∑ i, 4 * ‖coefficient (G := G) (A := A) (u i) p‖ ^ 2) μ[G] := by
    simpa only [Finset.mul_sum] using (integrable_finsetSum Finset.univ (fun i _ => hTerm i))
  exact ⟨hSum.congr hWeak, congrArg ((2 / 3 : ℝ) * ·) (integral_congr_ae hWeak)⟩

end Bolza.KYBall.KYNativeZTrialGradientEnergy

#print axioms Bolza.KYBall.KYNativeZTrialGradientEnergy.energy_eq_integral
