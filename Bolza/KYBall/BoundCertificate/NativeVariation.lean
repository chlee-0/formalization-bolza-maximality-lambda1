/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Inputs
import Bolza.T3NativeFullEnergy
import Bolza.FormPullbackAe

/-! The first variation on the native full-H1 domain used in the KY
octagon transfer. This fixes the trial readout before any numerical
enclosure is supplied. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.BoundCertificate.NativeVariation

open GluedCurve MeasureTheory WPNativeBolzaEvaluation Bundle
open scoped ContDiff ENNReal Manifold UpperHalfPlane

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "vol" => BolzaSpectralInput.nativeVolume G

/-- The selected half-gradient of the actual weak H1 gradient. -/
def coefficient (u : Reference.H1 G A) : Space → ℂ := by
  letI := gR
  let grad : Reference.H1 G A → Space → ThinPartFermi.Plane :=
    ThinPartSourceH1.gradient G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A
  exact LocalMaximalityCurveH1Coefficient.raw MeasurableFrame.canonicalCover G.rho
    (grad u)

/-- Literal contracted first variation with native volume. The weak gradient
allows the piecewise smooth octagon trials as well as the smooth eigenframe. -/
def q1 (nu : Space → ℂ) (u v : Reference.H1 G A) : ℝ :=
  FormPullback.variation vol nu (coefficient (G := G) (A := A) u) (coefficient (G := G) (A := A) v)

def column (P : Inputs.Frame G A) (i : Fin 3) : Reference.H1 G A :=
  Reference.lift G A (P.phi i) (P.smooth i)

theorem q1_lift (nu : Space → ℂ) (f g : Space → ℝ)
    (hf : Reference.Smooth f) (hg : Reference.Smooth g) :
    q1 (G := G) (A := A) nu (Reference.lift G A f hf) (Reference.lift G A g hg) =
      Inputs.Q1 G nu f g := by
  exact FormPullbackAe.variation_congr_ae vol nu nu _ (Reference.gradient G f) _
    (Reference.gradient G g)
    (Filter.EventuallyEq.refl _ _) (T3NativeH1Coefficient.smooth_raw_ae G A f hf)
    (T3NativeH1Coefficient.smooth_raw_ae G A g hg)

/-- The existing full-H1 coefficient admission makes this literal integral
a bilinear form and bounds it in the native Dirichlet seminorm. -/
theorem q1_bilinear (nu : Space → ℂ) (k : ℝ) (hk : 0 ≤ k)
    (hnu : AEStronglyMeasurable nu (BolzaSpectralInput.nativeVolume G))
    (hcap : ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G, ‖nu p‖ ≤ k) :
    ∃ B : Reference.Bilin G A,
      (∀ u v, B u v = q1 (G := G) (A := A) nu u v) ∧
      ∀ u v, |B u v| ≤ (2 * k) *
        Real.sqrt (Reference.energy G A u u) * Real.sqrt (Reference.energy G A v v) := by
  obtain ⟨D, hD, hRaw, hEnergy, _⟩ := T3NativeFullEnergy.admission G A
  refine ⟨GradientForm.l2Form vol D hD nu k hnu hcap, ?_, ?_⟩
  · intro u v
    exact FormPullbackAe.variation_congr_ae vol nu nu (D u) _ (D v) _
      (Filter.EventuallyEq.refl _ _) (hRaw u) (hRaw v)
  · exact GradientForm.form_energy_domination vol D hD nu k hk hnu hcap
      (Reference.energy G A) (fun u => (hEnergy u).symm)

/-- Transfer a signed entry by the two native error energies. -/
theorem q1_error (nu : Space → ℂ) (k : ℝ) (hk : 0 ≤ k)
    (hnu : AEStronglyMeasurable nu (BolzaSpectralInput.nativeVolume G))
    (hcap : ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G, ‖nu p‖ ≤ k)
    (u v u' v' : Reference.H1 G A) (Eu Ev : ℝ)
    (hu : Reference.energy G A (u' - u) (u' - u) ≤ Eu)
    (hv : Reference.energy G A (v' - v) (v' - v) ≤ Ev) :
    |q1 (G := G) (A := A) nu u' v' - q1 (G := G) (A := A) nu u v| ≤
      (2 * k) * (Real.sqrt Eu * Real.sqrt (Reference.energy G A v v) +
        Real.sqrt (Reference.energy G A u u) * Real.sqrt Ev + Real.sqrt Eu * Real.sqrt Ev) := by
  obtain ⟨B, hB, hdom⟩ := q1_bilinear (G := G) (A := A) nu k hk hnu hcap
  rw [← hB u' v', ← hB u v]
  exact BilinearTransfer.transfer_of_energy_le (Reference.energy G A) B (2 * k)
    (mul_nonneg (by norm_num) hk) hdom u v u' v' Eu Ev hu hv

end Bolza.KYBall.BoundCertificate.NativeVariation
