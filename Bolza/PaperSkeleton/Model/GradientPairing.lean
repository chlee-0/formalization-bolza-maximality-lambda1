/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Model.SmoothMetricTransport

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.SmoothMetricTransport
open Topology Bundle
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
variable (f : N → M) (sm : IsLocalDiffeomorph P P ∞ f)
    (hg : ∀ (x : N) (u v : TangentSpace P x),
      inner ℝ (mfderiv P P f x u) (mfderiv P P f x v) = inner ℝ u v)

local notation "IR" => 𝓘(ℝ, ℝ)

include sm hg in
/-- Pullback preserves the defining metric pairing of the gradient. -/
theorem gradient_pair_pullback (g : M → ℝ) (hs : ContMDiff P IR ∞ g)
    (Y : (y : M) → TangentSpace P y)
    (hY : ∀ y v, inner ℝ (Y y) v =
      (NormedSpace.fromTangentSpace (g y)) (mfderiv P IR g y v))
    (x : N) (v : TangentSpace P x) :
    inner ℝ (VectorField.mpullback P P f Y x) v =
      (NormedSpace.fromTangentSpace ((g ∘ f) x)) (mfderiv P IR (g ∘ f) x v) := by
  rw [← hg x, pullback_forward f sm Y x, hY,
    mfderiv_comp x (hs.mdifferentiable (by simp) (f x)) (sm.mdifferentiable (by simp) x)]
  rfl

end LocalIsometry
end Bolza.SmoothMetricTransport
