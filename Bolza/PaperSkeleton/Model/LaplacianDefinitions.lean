/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartMetricDivergence
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

@[expose] public section
noncomputable section
open Topology Bundle
open scoped ContDiff Manifold Bundle UpperHalfPlane

local notation "Plane" => ℝ × ℝ
local notation "P" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

namespace Bolza.PaperSkeleton.Model

/-- The positive eigenvalues of the Laplace–Beltrami operator with the sign `-div grad`
and nonzero smooth eigenfunctions. -/
def positiveClassicalEigenvalues (N : Type*) [TopologicalSpace N] [ChartedSpace Plane N]
    [IsManifold P ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace P x)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun x : N => TangentSpace P x)] : Set ℝ :=
  {t : ℝ | 0 < t ∧ ∃ g : N → ℝ, ContMDiff P IR ∞ g ∧ g ≠ 0 ∧
    ∀ y, -TauCeti.Manifold.laplaceBeltrami P g y = t * g y}

/-- The infimum of the positive eigenvalues of the Laplace–Beltrami operator with the sign
`-div grad` and nonzero smooth eigenfunctions. -/
def firstEigenvalue (N : Type*) [TopologicalSpace N] [ChartedSpace Plane N] [IsManifold P ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace P x)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun x : N => TangentSpace P x)] : ℝ :=
  sInf (positiveClassicalEigenvalues N)

end Bolza.PaperSkeleton.Model

namespace Bolza

open Bolza.PaperSkeleton

/-- The infimum of the positive eigenvalues of the Laplace–Beltrami operator with the sign
`-div grad` and nonzero smooth eigenfunctions. -/
abbrev firstEigenvalue (N : Type) [TopologicalSpace N] [ChartedSpace Plane N]
    [IsManifold P ∞ N] [RiemannianBundle (fun x : N => TangentSpace P x)]
    [IsContMDiffRiemannianBundle P ∞ Plane (fun x : N => TangentSpace P x)] : ℝ :=
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun x : N => TangentSpace P x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  Model.firstEigenvalue N

end Bolza
