/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.Model.GradientRegularity
import Bolza.PaperSkeleton.Model.ClassicalFirstValue

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Topology Bundle
open scoped ContDiff Manifold InnerProductSpace Bundle
open Bolza.ThinPartFermi
namespace Bolza.PaperSkeleton.Model
local notation "P" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
open Bolza.SmoothMetricTransport


variable {N : Type*} [TopologicalSpace N] [ChartedSpace Plane N] [IsManifold P ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace P x)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun x : N => TangentSpace P x)]

/-- Identify the positive classical eigenvalues by transport in both directions. -/
theorem positiveClassicalEigenvalues_eq_quotient (X : Surface)
    (f : X.carrier → N) (k : N → X.carrier)
    (hf : IsLocalDiffeomorph P P ∞ f) (hk : IsLocalDiffeomorph P P ∞ k)
    (hl : Function.LeftInverse k f) (hr : Function.RightInverse k f)
    (hfmetric : ∀ (x : X.carrier) (u v : TangentSpace P x),
      inner ℝ (mfderiv P P f x u) (mfderiv P P f x v) = inner ℝ u v)
    (hkmetric : ∀ (x : N) (u v : TangentSpace P x),
      inner ℝ (mfderiv P P k x u) (mfderiv P P k x v) = inner ℝ u v) :
    positiveClassicalEigenvalues N =
      {t : ℝ | 0 < t ∧ ∃ g : X.carrier → ℝ, ContMDiff P IR ∞ g ∧ g ≠ 0 ∧
        ∀ y, laplacian X g y = t * g y} := by
  letI := regularMetric X
  unfold positiveClassicalEigenvalues
  ext t
  constructor
  · rintro ⟨ht, g, hs, hn, he⟩
    refine ⟨ht, g ∘ f, hs.comp hf.contMDiff, ?_, ?_⟩
    · intro hz
      apply hn
      funext y
      exact (congrArg g (hr y)).symm.trans (congrFun hz (k y))
    intro y
    rw [← congrFun (positiveLaplacian_eq X _ (hs.comp hf.contMDiff)) y,
      ← positiveLaplacian_pullback f hf hfmetric g hs y
        (metricGradient_regular_of_inverse X f k hf.contMDiff hk hr hkmetric g hs (f y))]
    exact he (f y)
  · rintro ⟨ht, g, hs, hn, he⟩
    refine ⟨ht, g ∘ k, hs.comp hk.contMDiff, ?_, ?_⟩
    · intro hz
      apply hn
      funext y
      exact (congrArg g (hl y)).symm.trans (congrFun hz (f y))
    intro y
    rw [← positiveLaplacian_pullback k hk hkmetric g hs y
      (metricGradient_regular X g hs (k y)), congrFun (positiveLaplacian_eq X g hs) (k y)]
    exact he (k y)

/-- Identify the classical first value with the first value on a quotient representative. -/
theorem firstEigenvalue_eq_lambda1 (X : Surface)
    (f : X.carrier → N) (k : N → X.carrier)
    (hf : IsLocalDiffeomorph P P ∞ f) (hk : IsLocalDiffeomorph P P ∞ k)
    (hl : Function.LeftInverse k f) (hr : Function.RightInverse k f)
    (hfmetric : ∀ (x : X.carrier) (u v : TangentSpace P x),
      inner ℝ (mfderiv P P f x u) (mfderiv P P f x v) = inner ℝ u v)
    (hkmetric : ∀ (x : N) (u v : TangentSpace P x),
      inner ℝ (mfderiv P P k x u) (mfderiv P P k x v) = inner ℝ u v) :
    firstEigenvalue N = lambda1 X :=
  (congrArg sInf (positiveClassicalEigenvalues_eq_quotient X f k hf hk hl hr hfmetric hkmetric)).trans
    (sInf_positive_classical X)

end Bolza.PaperSkeleton.Model
