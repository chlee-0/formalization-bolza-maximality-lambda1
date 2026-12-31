/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeTrialTestSupport
import Bolza.KYBall.BoundCertificate.NativeVariation
import Bolza.KYBall.ResidualUniformError

/-! The C¹ trial squares use the classical product rule on the native cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeTrialSquareGradient

open Bundle GluedCurve MeasureTheory WPNativeBolzaEvaluation
open scoped ContDiff ENNReal InnerProductSpace Manifold
open NativeTrialTestSupport (classicalGradient)
open BoundCertificate.NativeVariation (coefficient)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback

theorem classicalGradient_sq {f : Space → ℝ} (hf : ContMDiff P IR 1 f) (p : Space) :
    classicalGradient G (fun q => f q ^ 2) p = (2 * f p) • classicalGradient G f p := by
  letI := gR
  let d := OctagonTrialC1Admission.c1_gradient_pair G.group G.disjoint G.projection
    G.quotient G.projection_eq G.localDiffeo HG
  have hsq : ContMDiff P IR 1 (fun q => f q * f q) := hf.mul hf
  have hdf := (hf.mdifferentiable (by simp) p).hasMFDerivAt
  have hdsq := (hdf.mul hdf).mfderiv
  simp only [pow_two]
  apply ext_inner_right ℝ (E := TangentSpace P p)
  intro v
  rw [real_inner_smul_left, d _ hsq, d f hf]
  change (NormedSpace.fromTangentSpace ((f * f) p)) (mfderiv P IR (f * f) p v) = _
  rw [hdsq]
  simp only [IsAddApply.add_apply, IsSMulApply.smul_apply, smul_eq_mul]
  let fv := NormedSpace.fromTangentSpace (f p) (mfderiv P IR f p v)
  change f p * fv + f p * fv = (2 * f p) * fv
  ring

/-- On the admitted native square, the half-gradient obeys the same
pointwise product rule as the true gradient. -/
theorem coefficient_sq_ae {f : Space → ℝ} (hf : ContMDiff P IR 1 f)
    (u w : Reference.H1 G A)
    (hu : ∀ᵐ p ∂μ, Reference.value G A u p = f p)
    (hw : ∀ᵐ p ∂μ, Reference.value G A w p = f p ^ 2) :
    ∀ᵐ p ∂μ, coefficient (G := G) (A := A) w p =
      (2 * f p) • coefficient (G := G) (A := A) u p := by
  let raw := LocalMaximalityCurveH1Coefficient.raw MeasurableFrame.canonicalCover G.rho
  have hr₁ := LocalMaximalityCurveH1Coefficient.raw_congr_ae
    MeasurableFrame.canonicalCover G.rho μ _ _
    (NativeTrialTestSupport.gradient_of_c1_value G A u f hf hu)
  have hr₂ := LocalMaximalityCurveH1Coefficient.raw_congr_ae
    MeasurableFrame.canonicalCover G.rho μ _ _
    (NativeTrialTestSupport.gradient_of_c1_value G A w (fun p => f p ^ 2) (hf.pow 2) hw)
  filter_upwards [hr₁, hr₂] with p hp hq
  change coefficient (G := G) (A := A) u p = raw (classicalGradient G f) p at hp
  change coefficient (G := G) (A := A) w p =
    raw (classicalGradient G (fun p => f p ^ 2)) p at hq
  rw [hp, hq]
  have hr : raw (fun q => (2 * f p) • classicalGradient G f q) p =
      (2 * f p) • raw (classicalGradient G f) p :=
    congrFun (LocalMaximalityCurveH1Coefficient.raw_smul
      MeasurableFrame.canonicalCover G.rho (2 * f p) (classicalGradient G f)) p
  rw [← hr]
  letI := ThinPartRealModel.chartedSpace Space
  obtain ⟨j, hj⟩ := MeasurableFrame.canonicalCover.mem_cell p
  unfold raw LocalMaximalityCurveH1Coefficient.raw
  rw [LocalMaximalityCurveCoefficient.coefficient_of_mem _ _ _ hj,
    LocalMaximalityCurveCoefficient.coefficient_of_mem _ _ _ hj, classicalGradient_sq G hf]

end Bolza.KYBall.NativeTrialSquareGradient

#print axioms Bolza.KYBall.NativeTrialSquareGradient.classicalGradient_sq
#print axioms Bolza.KYBall.NativeTrialSquareGradient.coefficient_sq_ae
