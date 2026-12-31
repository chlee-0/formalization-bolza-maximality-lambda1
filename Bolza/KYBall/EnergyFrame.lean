/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Budgets
import Bolza.T3NativeBaselineActual

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.EnergyFrame

open MeasureTheory GluedCurve Bundle WPNativeBolzaEvaluation
open scoped Manifold ContDiff InnerProductSpace

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

def phi (P : Inputs.Frame G A) (i : Fin 3) : Reference.H1 G A :=
  Reference.lift G A (P.phi i) (P.smooth i)

def corrector (P : Inputs.Frame G A) (x : Fin 3 → ℝ) (i : Fin 3) : Reference.H1 G A :=
  -(x i • Reference.lift G A (Inputs.Z P i) (Inputs.smooth_Z P i))

def X (P : Inputs.Frame G A) (i : Fin 3) : Space → ℂ := Reference.gradient G (P.phi i)

def Y (P : Inputs.Frame G A) (x : Fin 3 → ℝ) (i : Fin 3) (p : Space) : ℂ :=
  -(x i • Reference.gradient G (Inputs.Z P i) p)

theorem trial_eq (P : Inputs.Frame G A) (x : Fin 3 → ℝ) (i : Fin 3) :
    Budgets.trial P x i = phi P i + corrector P x i := by
  rw [Budgets.trial, phi, corrector, sub_eq_add_neg]

theorem smooth_readouts (P : Inputs.Frame G A) (x : Fin 3 → ℝ)
    (D : Reference.H1 G A →ₗ[ℝ] (Space → ℂ))
    (hSmooth : ∀ f hf, D (Reference.lift G A f hf) =ᵐ[BolzaSpectralInput.nativeVolume G]
      Reference.gradient G f) :
    (∀ i, D (phi P i) =ᵐ[BolzaSpectralInput.nativeVolume G] X P i) ∧
    (∀ i, D (corrector P x i) =ᵐ[BolzaSpectralInput.nativeVolume G] Y P x i) := by
  refine ⟨fun i => hSmooth (P.phi i) (P.smooth i), fun i => ?_⟩
  unfold corrector
  rw [map_neg, map_smul]
  filter_upwards [hSmooth (Inputs.Z P i) (Inputs.smooth_Z P i)] with p hp
  change -(x i • D (Reference.lift G A (Inputs.Z P i) (Inputs.smooth_Z P i)) p) = _
  rw [hp] <;> rfl

theorem eigen_eq (P : Inputs.Frame G A) (i : Fin 3) (v : Reference.H1 G A) :
    Reference.energy G A (phi P i) v =
      BolzaSpectralInput.lambdaB G A * Reference.mass G A (phi P i) v := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let hg := LocalMaximalityCurveDensityRegularity.cover_isometry
    G.metric G.projection G.localDiffeo G.pullback
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection
    G.localDiffeo hg (T3NativeWPCover.surjective G)
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, ThinPartFermi.Plane) 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace 𝓘(ℝ, ThinPartFermi.Plane) p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  have hm : Reference.value G A (phi P i) ∈ BolzaSpectralInput.eigenspace G A := by
    rw [← P.span_eq]
    exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨f, hf, he⟩ := T3NativeBaselineActual.first_eigen_identity G A _ hm
  have h : f = phi P i := Subtype.ext hf
  subst f
  exact he v

end Bolza.KYBall.EnergyFrame
