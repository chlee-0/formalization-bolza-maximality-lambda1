/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.FirstEnclosureClose
import Bolza.KYBall.Budgets
import Bolza.KYBall.JoinFrameIntegrability

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.JoinTrialMean

open GluedCurve Bundle MeasureTheory WPNativeBolzaEvaluation
open scoped Manifold ContDiff UpperHalfPlane

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

private theorem mass_one (u : Reference.H1 G A) :
    Reference.mass G A (Reference.one G A) u =
      ∫ p, Reference.value G A u p ∂BolzaSpectralInput.nativeVolume G := by
  change inner ℝ (Reference.value G A (Reference.one G A)) (Reference.value G A u) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Reference.one_ae G A] with p hp
  rw [hp]
  simp

private theorem phi_zero (P : Inputs.Frame G A) (i : Fin 3) :
    Reference.mass G A (Reference.one G A) (Reference.lift G A (P.phi i) (P.smooth i)) = 0 := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let hg := LocalMaximalityCurveDensityRegularity.cover_isometry
    G.metric G.projection G.localDiffeo G.pullback
  let v := Reference.value G A (Reference.lift G A (P.phi i) (P.smooth i))
  have hv : v ∈ BolzaSpectralInput.eigenspace G A := by
    rw [← P.span_eq]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hz := ThinPartFourthMinMax.source_eigen_mean G.group G.disjoint G.projection
    G.quotient G.projection_eq G.localDiffeo hg A (BolzaSpectralInput.lambdaB G A)
    (FirstEnclosureClose.first_pos G A).ne' hv
  rw [mass_one]
  exact (ThinPartFourthMinMax.sourceZeroMean_iff G.group G.disjoint G.projection
    G.quotient G.projection_eq G.localDiffeo hg v).mp hz

private theorem phi_square_integral (P : Inputs.Frame G A) (i : Fin 3) :
    (∫ p, P.phi i p ^ 2 ∂BolzaSpectralInput.nativeVolume G) = 1 := by
  let u := Reference.lift G A (P.phi i) (P.smooth i)
  have hinner : inner ℝ (Reference.value G A u) (Reference.value G A u) = 1 := by
    simpa only [u, if_pos rfl, if_true] using (orthonormal_iff_ite.mp P.ortho i i)
  rw [L2.inner_def] at hinner
  refine (integral_congr_ae ?_).trans hinner
  filter_upwards [T3AxialBaseline.liftSmooth_ae G A (P.phi i) (P.smooth i)] with p hp
  change P.phi i p ^ 2 = inner ℝ (Reference.value G A u p) (Reference.value G A u p)
  change Reference.value G A u p = P.phi i p at hp
  simp only [hp, Real.inner_apply, pow_two]

private theorem corrector_zero (P : Inputs.Frame G A) (i : Fin 3) :
    Reference.mass G A (Reference.one G A)
      (Reference.lift G A (Inputs.Z P i) (Inputs.smooth_Z P i)) = 0 := by
  have hi (j : Fin 3) :
      Integrable (fun p => P.phi j p ^ 2) (BolzaSpectralInput.nativeVolume G) := by
    simpa only [pow_two] using JoinFrameIntegrability.phi_mul_integrable P j j
  rw [mass_one]
  have hz : (∫ p, Inputs.Z P i p ∂BolzaSpectralInput.nativeVolume G) = 0 := by
    unfold Inputs.Z
    rw [integral_sub (hi (i + 1)) (hi (i + 2)), phi_square_integral, phi_square_integral, sub_self]
  refine (integral_congr_ae ?_).trans hz
  exact T3AxialBaseline.liftSmooth_ae G A (Inputs.Z P i) (Inputs.smooth_Z P i)

/-- The corrected trial has reference mean zero by the first eigenvalue and orthonormality. -/
theorem trial_mean_zero (P : Inputs.Frame G A) (x : Budgets.Triple) (i : Fin 3) :
    Reference.mass G A (Reference.one G A) (Budgets.trial P x i) = 0 := by
  simp only [Budgets.trial, map_sub, map_smul, phi_zero, corrector_zero, smul_zero, sub_zero]

end Bolza.KYBall.JoinTrialMean

#print axioms Bolza.KYBall.JoinTrialMean.trial_mean_zero
