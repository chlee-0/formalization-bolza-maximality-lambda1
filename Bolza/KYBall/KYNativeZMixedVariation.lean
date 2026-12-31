/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZCorrectorEnergy

/-! The native first variation on the admitted C¹ trial and its corrector. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZMixedVariation

open Filter GluedCurve MeasureTheory
open scoped ContDiff Manifold
open WPNativeBolzaEvaluation (Geometry)
open BoundCertificate.NativeVariation (coefficient q1)
open NativeFrameRemainingBounds (trialCorrector)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "μ[" G "]" => BolzaSpectralInput.nativeVolume G
local notation "d" => LocalMaximalityCurveH1Coefficient.raw MeasurableFrame.canonicalCover

/-- The integrand uses the classical half-gradients in the same selected native frame as `nu`. -/
def density (G : Geometry) (nu : Space → ℂ) (f g : Space → ℝ) (p : Space) : ℝ :=
  -8 * (nu p * d G.rho (NativeTrialTestSupport.classicalGradient G f) p *
    d G.rho (NativeTrialTestSupport.classicalGradient G g) p).re

/-- C¹ representatives give an integrable first variation and compute its weak H¹ form. -/
theorem q1_eq_integral (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (nu : Space → ℂ) {K : ℝ} (hMeas : AEStronglyMeasurable nu μ[G])
    (hCap : ∀ᵐ p ∂μ[G], ‖nu p‖ ≤ K)
    (u v : Reference.H1 G A) (f g : Space → ℝ)
    (hf : ContMDiff P IR 1 f) (hg : ContMDiff P IR 1 g)
    (hu : ∀ᵐ p ∂μ[G], Reference.value G A u p = f p)
    (hv : ∀ᵐ p ∂μ[G], Reference.value G A v p = g p) :
    Integrable (density G nu f g) μ[G] ∧
      q1 (G := G) (A := A) nu u v = ∫ p, density G nu f g p ∂μ[G] := by
  obtain ⟨L, hL, hRaw, _⟩ := T3NativeFullEnergy.admission G A
  have hU := LocalMaximalityCurveH1Coefficient.raw_congr_ae MeasurableFrame.canonicalCover
    G.rho μ[G] _ _ (NativeTrialTestSupport.gradient_of_c1_value G A u f hf hu)
  have hV := LocalMaximalityCurveH1Coefficient.raw_congr_ae MeasurableFrame.canonicalCover
    G.rho μ[G] _ _ (NativeTrialTestSupport.gradient_of_c1_value G A v g hg hv)
  have ha : MemLp (d G.rho (NativeTrialTestSupport.classicalGradient G f)) 2 μ[G] :=
    MemLp.ae_eq ((hRaw u).trans hU) (hL u)
  have hb : MemLp (d G.rho (NativeTrialTestSupport.classicalGradient G g)) 2 μ[G] :=
    MemLp.ae_eq ((hRaw v).trans hV) (hL v)
  refine ⟨(GradientForm.variation_integrable hMeas hCap ha hb).const_mul (-8), ?_⟩
  calc
    _ = FormPullback.variation μ[G] nu
          (d G.rho (NativeTrialTestSupport.classicalGradient G f))
          (d G.rho (NativeTrialTestSupport.classicalGradient G g)) :=
      FormPullbackAe.variation_congr_ae μ[G] nu nu _ _ _ _
        (Filter.EventuallyEq.refl _ _) hU hV
    _ = _ := by unfold FormPullback.variation density; rw [integral_const_mul]

/-- The specialization uses the exact corrector from the six trial-row bounds. -/
theorem trial_corrector_eq (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (nu : Space → ℂ) {K : ℝ} (hMeas : AEStronglyMeasurable nu μ[G])
    (hCap : ∀ᵐ p ∂μ[G], ‖nu p‖ ≤ K)
    (t : Fin 3 → Space → ℝ) (ht : ∀ j, ContMDiff P IR 1 (t j))
    (i : Fin 3) (u : Reference.H1 G A) (hu : ∀ᵐ p ∂μ[G], Reference.value G A u p = t i p) :
    let f := fun p => t (i + 1) p ^ 2 - t (i + 2) p ^ 2
    Integrable (density G nu (t i) f) μ[G] ∧
      q1 (G := G) (A := A) nu u (trialCorrector t ht i) = ∫ p, density G nu (t i) f p ∂μ[G] :=
  q1_eq_integral G A nu hMeas hCap u (trialCorrector t ht i) (t i) _ (ht i)
    (((ht (i + 1)).pow 2).sub ((ht (i + 2)).pow 2)) hu
    (KYNativeZCorrectorEnergy.corrector_value G A t ht i)

end Bolza.KYBall.KYNativeZMixedVariation

#print axioms Bolza.KYBall.KYNativeZMixedVariation.q1_eq_integral
#print axioms Bolza.KYBall.KYNativeZMixedVariation.trial_corrector_eq
