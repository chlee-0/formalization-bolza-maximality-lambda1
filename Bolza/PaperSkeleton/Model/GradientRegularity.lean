/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.Model.QuotientLaplacian

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Topology Bundle
open TauCeti.Manifold (mgradient)
open scoped ContDiff Manifold InnerProductSpace Bundle
open Bolza.ThinPartFermi
namespace Bolza.PaperSkeleton.Model
local notation "P" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
open Bolza.SmoothMetricTransport

theorem metricGradient_regular (X : Surface) (g : X.carrier → ℝ) (hs : ContMDiff P IR ∞ g) :
    letI := regularMetric X
    MDifferentiable P (P).tangent
      (fun y => (⟨y, mgradient P g y⟩ : TangentBundle P X.carrier)) := by
  letI := regularMetric X
  have hgrad : mgradient P g = ThinPartSourceSmooth.gradient X.group X.disjoint X.quotient g := by
    exact ThinPartSourceSmooth.gradient_unique X.group X.disjoint X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback g hs (mgradient P g) (metricGradient_pair g)
  rw [hgrad]
  exact (ThinPartSourceSmooth.gradientTest X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo g hs).regular.mdifferentiable (by simp)

/-- Transfer differentiability from the quotient along a smooth inverse isometry. -/
theorem metricGradient_regular_of_inverse (X : Surface)
    {N : Type*} [TopologicalSpace N] [ChartedSpace Plane N] [IsManifold P ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace P x)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun x : N => TangentSpace P x)]
    (f : X.carrier → N) (k : N → X.carrier)
    (hf : ContMDiff P P ∞ f) (hk : IsLocalDiffeomorph P P ∞ k)
    (hinv : Function.RightInverse k f)
    (hg : ∀ (x : N) (u v : TangentSpace P x),
      inner ℝ (mfderiv P P k x u) (mfderiv P P k x v) = inner ℝ u v)
    (g : N → ℝ) (hs : ContMDiff P IR ∞ g) (x : N) :
    MDifferentiableAt P (P).tangent
      (fun y => (⟨y, mgradient P g y⟩ : TangentBundle P N)) x := by
  letI := regularMetric X
  have hd := metricGradient_regular X (g ∘ f) (hs.comp hf) (k x)
  have hp := hd.mpullback_vectorField (hk.contMDiff x)
    (hk.isInvertible_mfderiv (by simp) x) (by simp)
  have he : (g ∘ f) ∘ k = g := funext fun y => congrArg g (hinv y)
  rw [metricGradient_pullback k hk hg (g ∘ f) (hs.comp hf), he] at hp
  exact hp

end Bolza.PaperSkeleton.Model
