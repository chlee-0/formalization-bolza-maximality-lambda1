/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZTrialGradientEnergy
import Bolza.KYBall.NativeFrameRemainingBounds

/-! Classical Dirichlet energy of the actual admitted C¹ trial corrector. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZCorrectorEnergy

open GluedCurve MeasureTheory
open scoped ContDiff Manifold
open WPNativeBolzaEvaluation (Geometry)
open KYNativeZTrialGradientEnergy (gradientSquare)
open NativeFrameRemainingBounds (trialSquare trialSquare_ae trialCorrector)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "μ[" G "]" => BolzaSpectralInput.nativeVolume G

/-- Compute the native Dirichlet energy of a C¹ representative of an H¹ element. -/
theorem energy_eq_integral (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (u : Reference.H1 G A) (f : Space → ℝ) (hf : ContMDiff P IR 1 f)
    (hu : ∀ᵐ p ∂μ[G], Reference.value G A u p = f p) :
    Integrable (gradientSquare G f) μ[G] ∧
      Reference.energy G A u u = ∫ p, gradientSquare G f p ∂μ[G] := by
  obtain ⟨L, hL, hRaw, hEnergy, _, _, _, _, _⟩ := T3NativeFullEnergy.admission G A
  have hCoef := LocalMaximalityCurveH1Coefficient.raw_congr_ae MeasurableFrame.canonicalCover G.rho
    μ[G] _ _ (NativeTrialTestSupport.gradient_of_c1_value G A u f hf hu)
  have h : (fun p => 4 * ‖L u p‖ ^ 2) =ᵐ[μ[G]] gradientSquare G f := by
    filter_upwards [hRaw u, hCoef] with p h₁ h₂
    exact congrArg (fun z : ℂ => 4 * ‖z‖ ^ 2) (h₁.trans h₂)
  refine ⟨((hL u).norm.integrable_sq.const_mul 4).congr h, ?_⟩
  calc
    Reference.energy G A u u = GradientForm.energy μ[G] (L u) := (hEnergy u).symm
    _ = ∫ p, 4 * ‖L u p‖ ^ 2 ∂μ[G] := by rw [GradientForm.energy, integral_const_mul]
    _ = ∫ p, gradientSquare G f p ∂μ[G] := integral_congr_ae h

/-- The admitted corrector has the literal difference of squared columns as its value. -/
theorem corrector_value (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (t : Fin 3 → Space → ℝ) (ht : ∀ i, ContMDiff P IR 1 (t i)) (i : Fin 3) :
    ∀ᵐ p ∂μ[G], Reference.value G A (trialCorrector t ht i) p =
      t (i + 1) p ^ 2 - t (i + 2) p ^ 2 := by
  let u : Reference.H1 G A := trialSquare (t (i + 1)) (ht (i + 1))
  let v : Reference.H1 G A := trialSquare (t (i + 2)) (ht (i + 2))
  change ∀ᵐ p ∂μ[G], (Reference.value G A u - Reference.value G A v) p = _
  filter_upwards [Lp.coeFn_sub (Reference.value G A u) (Reference.value G A v),
    trialSquare_ae (G := G) (A := A) (t (i + 1)) (ht (i + 1)),
    trialSquare_ae (G := G) (A := A) (t (i + 2)) (ht (i + 2))] with p hp hu hv
  rw [hp, Pi.sub_apply, hu, hv]

/-- This identity uses the same H¹ corrector as the frame-transfer bound. -/
theorem corrector_energy_eq (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (t : Fin 3 → Space → ℝ) (ht : ∀ i, ContMDiff P IR 1 (t i)) (i : Fin 3) :
    let f := fun p => t (i + 1) p ^ 2 - t (i + 2) p ^ 2
    let u : Reference.H1 G A := trialCorrector t ht i
    Integrable (gradientSquare G f) μ[G] ∧
      Reference.energy G A u u = ∫ p, gradientSquare G f p ∂μ[G] :=
  energy_eq_integral G A (trialCorrector t ht i) _
    (((ht (i + 1)).pow 2).sub ((ht (i + 2)).pow 2)) (corrector_value G A t ht i)

end Bolza.KYBall.KYNativeZCorrectorEnergy

#print axioms Bolza.KYBall.KYNativeZCorrectorEnergy.energy_eq_integral
#print axioms Bolza.KYBall.KYNativeZCorrectorEnergy.corrector_value
#print axioms Bolza.KYBall.KYNativeZCorrectorEnergy.corrector_energy_eq
