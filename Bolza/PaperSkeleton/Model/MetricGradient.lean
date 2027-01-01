/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Model.GradientPairing

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.SmoothMetricTransport
open Topology Bundle
open TauCeti.Manifold (mgradient)
open scoped ContDiff Manifold Bundle UpperHalfPlane
open ThinPartFermi
local notation "P" => 𝓘(ℝ, Plane)

section LocalIsometry
variable {N M : Type*} [TopologicalSpace N] [ChartedSpace Plane N] [IsManifold P ∞ N]
    [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ∞ M]
    [RiemannianBundle (fun x : N => TangentSpace P x)]
    [RiemannianBundle (fun y : M => TangentSpace P y)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun x : N => TangentSpace P x)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)]

local notation "IR" => 𝓘(ℝ, ℝ)

theorem metricGradient_pair (g : M → ℝ) (y : M) (v : TangentSpace P y) :
    inner ℝ (mgradient P g y) v =
      (NormedSpace.fromTangentSpace (g y)) (mfderiv P IR g y v) := by
  exact TauCeti.Manifold.inner_mgradient v

variable (f : N → M) (sm : IsLocalDiffeomorph P P ∞ f)
    (hg : ∀ (x : N) (u v : TangentSpace P x),
      inner ℝ (mfderiv P P f x u) (mfderiv P P f x v) = inner ℝ u v)

include sm hg in
/-- Smooth local isometries pull metric gradients back to metric gradients. -/
theorem metricGradient_pullback (g : M → ℝ) (hs : ContMDiff P IR ∞ g) :
    VectorField.mpullback P P f (mgradient P g) = mgradient P (g ∘ f) := by
  funext x
  exact ext_inner_right ℝ (E := TangentSpace P x) fun v =>
    (gradient_pair_pullback f sm hg g hs (mgradient P g) (metricGradient_pair g) x v).trans
      (metricGradient_pair (g ∘ f) x v).symm

include sm hg in
/-- Transport at points where the target gradient is differentiable. -/
theorem positiveLaplacian_pullback (g : M → ℝ) (hs : ContMDiff P IR ∞ g) (x : N)
    (hD : MDifferentiableAt P (P).tangent
      (fun y => (⟨y,mgradient P g y⟩ : TangentBundle P M)) (f x)) :
    -TauCeti.Manifold.laplaceBeltrami P g (f x) =
      -TauCeti.Manifold.laplaceBeltrami P (g ∘ f) x := by
  simp only [TauCeti.Manifold.laplaceBeltrami_def]
  rw [divergence_natural f sm hg (mgradient P g) x hD,
    metricGradient_pullback f sm hg g hs]

end LocalIsometry
end Bolza.SmoothMetricTransport
